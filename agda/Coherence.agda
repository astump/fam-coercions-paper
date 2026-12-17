open import lib
open import Tp
open import Declarative
open import Semantics
open import Algorithmic
open import Height

data _≃_ {A B : Tp} (c : A <: B) : A <: B → Set where
  -- TODO

record Applicative (F : Set → Set) : Set₁ where
  field pure : {A : Set} → A → F A
  field ap : {A B : Set} → F (A → B) → F A → F B

  -- TODO: laws



module interp {Base : Set} {F : Set → Set} {FM : Applicative F} where
  interp : Tp → Set
  interp N = Base
  interp (L t) = F (interp t)
  interp (s ⇒ t) = interp s → interp t

  interp-coe : {A B : Tp} → A <: B → (interp A → interp B)
  interp-coe A<:B = {!A!}

  -- This is false, see various counterexamples we came up with
  -- interp-sound : {A B : Tp} → {c₁ c₂ : A <: B} → c₁ ≃ c₂ → interp-coe c₁ ≡ interp-coe c₂
  -- interp-sound = {!!}

  -- Conjecture:
  interp-sound : {A B : Tp} → OneLevel A → OneLevel B → {c₁ c₂ : A <: B} → c₁ ≃ c₂ → interp-coe c₁ ≡ interp-coe c₂
  interp-sound = {!!}

------------------------------------------------------------

-- Normal coercions

infix 5 _<:ₙ_

_<:ₙ_ : Tp → Tp → Set
A <:ₙ B = Σ[ k ∈ ℤ ] ( ⟪ A ⟫ <[ k ] ⟪ B ⟫ )

eval : {A B : Tp} → (A <: B) → (A <:ₙ B)
eval = {!!}

reify : {A B : Tp} → (A <:ₙ B) → (A <: B)
reify = {!!}

reify-eval : {A B : Tp} (c : A <: B) → reify (eval c) ≃ c
reify-eval = {!!}
