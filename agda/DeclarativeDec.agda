open import lib
open import Tp
open import Declarative
open import Semantics
open import Algorithmic
open import Decproc
open import Soundness
open import Completeness
open import Dec
open import ExtraIntegerLemmas

-- L^n T <: T'  implies  T <: T',  by precomposition with pure^n.
iter<: : (n : ℕ) {T T' : Tp} → iter n L_ T <: T' → T <: T'
iter<: zero pf = pf
iter<: (suc n) pf = iter<: n (Trans Pure pf)

-- If a <[ k ] b  with  k <= 0  then  L^k a <: b, from which we can conclude  a <: b  by precomposing with pure.
lemma : {k : ℤ}{T T' : Tp!} → (k ≤ℤ 0ℤ ≡ tt) → T < k ] T' → ⟦ T ⟧ <: ⟦ T' ⟧
lemma {mkℤ zero triv} _ T<k]T' = Soundness T<k]T'
lemma {mkℤ (suc n) ff} _ T<k]T' = iter<: (suc n) (Soundness T<k]T')

lemma2 : {T T' : Tp} → ⟦ ⟪ T ⟫ ⟧ <: ⟦ ⟪ T' ⟫ ⟧ → T <: T'
lemma2 {T} {T'} pf rewrite ⟦⟪⟫⟧ T | ⟦⟪⟫⟧ T' = pf

lemma3 : {T T' : Tp} → T <: T' → ⟦ ⟪ T ⟫ ⟧ <: ⟦ ⟪ T' ⟫ ⟧
lemma3 {T} {T'} pf rewrite ⟦⟪⟫⟧ T | ⟦⟪⟫⟧ T' = pf

lemma4a : {T T' : Tp} → T <: T' → Σ[ k ∈ ℤ ] k ≤ℤ 0ℤ ≡ tt × ⟪ T ⟫ <[ k ] ⟪ T' ⟫
lemma4a {T} {T'} T<:T' = complete T<0]T
 where
  T<0]T : ⟪ T ⟫ < 0ℤ ] ⟪ T' ⟫
  T<0]T = Completeness (lemma3 T<:T')

lemma4b : {T T' : Tp} → T <: T' → Σ[ k ∈ ℤ ] ⟪ T ⟫ <[ k ] ⟪ T' ⟫
lemma4b {T} {T'} T<:T' = fst+thd (lemma4a T<:T')
 where
  fst+thd : Σ[ k ∈ ℤ ] k ≤ℤ 0ℤ ≡ tt × ⟪ T ⟫ <[ k ] ⟪ T' ⟫ → Σ[ k ∈ ℤ ] ⟪ T ⟫ <[ k ] ⟪ T' ⟫
  fst+thd (k , _ , pf) = k , pf

-- If a <[ k ] b with k > 0 then it is NOT the case that a <: b,
-- because if a <: b then a <[ j ] b with j ≤ 0, and by uniqueness j = k.

lemma5 : {T T' : Tp} {k : ℤ} → ⟪ T ⟫ <[ k ] ⟪ T' ⟫ → k ≤ℤ 0ℤ ≡ ff → T <: T' → ⊥ {lzero}
lemma5 {T} {T'} T<[k]T' k>0 T<:T' with lemma4a T<:T'
... | j , j≤0 , T<[j]T' with algo-uniq (<[]→<[]' T<[j]T') (<[]→<[]' T<[k]T')
... | refl with trans (sym k>0) j≤0
... | ()

decl-dec : (a b : Tp) → Dec (a <: b)
decl-dec a b with algo-dec ⟪ a ⟫ ⟪ b ⟫
... | inj₂ pf = inj₂ (λ a<:b → pf (lemma4b a<:b))
... | inj₁ (k , a<[k]b) with k ≤ℤ 0ℤ in k≤0
... | tt = inj₁ a<:b
  where
    -- First, algorithmic subtyping is sound with respect to almost-algorithmic subtyping, so
    -- we can conclude ⟪ a ⟫ < k ] ⟪ b ⟫ from  ⟪ a ⟫ <[ k ] ⟪ b ⟫
    a<k]b : ⟪ a ⟫ < k ] ⟪ b ⟫
    a<k]b = sound (≤ℤ-refl {k}) a<[k]b

    -- Next, almost-algorithmic subtyping is sound with respect to declarative, so we can conclude:
    ⟦⟪a⟫⟧<:⟦⟪b⟫⟧ : ⟦ ⟪ a ⟫ ⟧ <: ⟦ ⟪ b ⟫ ⟧
    ⟦⟪a⟫⟧<:⟦⟪b⟫⟧ = lemma k≤0 a<k]b

    -- Finally, we can simplify using the fact that ⟦_⟧ and ⟪_⟫ are inverse.  (See lemma2.)
    a<:b : a <: b
    a<:b = lemma2 ⟦⟪a⟫⟧<:⟦⟪b⟫⟧

... | ff = inj₂ λ a<:b → lemma5 a<[k]b k≤0 a<:b
