open import Tp
open import Semantics
open import Algorithmic
open import lib

------------------------------------------------------------
-- L-Height

height : Tp → ℕ
height N = 0
height (L tp) = suc (height tp)
height (s ⇒ t) = max (height s) (height t)

height! : Tp! → ℕ
height! (x !N) = x
height! (x ! s ⇒ t) = x + max (height! s) (height! t)

--------------------------------------------------
-- height! sound + complete

height!++ : (t : Tp!) → height! (Tp!++ t) ≡ suc (height! t)
height!++ (x !N) = refl
height!++ (x ! s ⇒ t) = refl

height!-sound : (t : Tp) → height t ≡ height! ⟪ t ⟫
height!-sound N = refl
height!-sound (L t) = trans (cong suc (height!-sound t)) (sym (height!++ ⟪ t ⟫))
height!-sound (s ⇒ t) rewrite height!-sound s | height!-sound t = refl

height-iter : (x : ℕ) {t : Tp} → height (iter x L_ t) ≡ x + height t
height-iter zero = refl
height-iter (suc x) = cong suc (height-iter x)

height!-complete : (t : Tp!) → height ⟦ t ⟧ ≡ height! t
height!-complete (x !N) = trans (height-iter x) (+0 x)
height!-complete (x ! s ⇒ t) = trans (height-iter x) (cong (λ # → x + #) (cong2 max (height!-complete s) (height!-complete t)))

------------------------------------------------------------
-- Height-restricted types: arrows are not allowed to increase height

Expansive : Tp → Set
Expansive N = ⊤
Expansive (L t) = Expansive t
Expansive (s ⇒ t) = (height s ≤ height t ≡ tt) × Expansive s × Expansive t

-- ≤-max : {n m : ℕ} → n ≤ m ≡ tt → max n m ≡ m
-- ≤-max le = {!!}

-- height!-⇒-Expansive : {x : ℕ} (s t : Tp!) → Expansive (x ! s ⇒ t) → height! (x ! s ⇒ t) ≡ x + height! t
-- height!-⇒-Expansive {x} s t (hs≤ht , _) = cong (x +_) (≤-max {height! s} {height! t} hs≤ht)

-- thm : (s t : Tp!) → Expansive s → {k : ℤ} → s <[ k ] t → toℤ (height! s) ≤ℤ k +ℤ toℤ (height! t) ≡ tt
-- thm (x !N) (y !N) _ {k} s-nat = {!!}
-- thm (x ! a₁ ⇒ b₁) (y ! a₂ ⇒ b₂) (a , R₁ , R₂) (s-fun a₂<a₁ b₁<b₂ k≤0 j≤-k) = {!!}

OneLevel : Tp → Set
OneLevel T = height T ≤ 1 ≡ tt × Expansive T
