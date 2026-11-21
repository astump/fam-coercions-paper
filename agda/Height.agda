open import Tp
open import Semantics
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
