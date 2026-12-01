{-# OPTIONS --safe --cubical --guardedness #-}

module XorPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua; ua→2; uaβ)
open import Cubical.Data.Bool.Base using (Bool; false; true; not)
open import Cubical.Data.Bool.Properties using (notEquiv; true≢false)
open import Cubical.Data.Empty.Base using (⊥)

-- The readout is fixed to Bool, with false as zero.
record Presentation : Type₁ where
  constructor presentation
  field
    Carrier : Type
    delta : Carrier → Carrier → Bool

open Presentation

xor : Bool → Bool → Bool
xor false b = b
xor true b = not b

xorPresentation : Presentation
xorPresentation = presentation Bool xor

xor-preserved : (a b : Bool) → xor a b ≡ xor (not a) (not b)
xor-preserved false false = refl
xor-preserved false true  = refl
xor-preserved true  false = refl
xor-preserved true  true  = refl

xor-along-flip : PathP (λ i → ua notEquiv i → ua notEquiv i → Bool) xor xor
xor-along-flip = ua→2 {e₁ = notEquiv} {e₂ = notEquiv} {C = λ _ → Bool} xor-preserved

flip-path : xorPresentation ≡ xorPresentation
flip-path i = presentation (ua notEquiv i) (xor-along-flip i)

flip-path-transports-false : transport (cong Carrier flip-path) false ≡ true
flip-path-transports-false = uaβ notEquiv false

flip-path-distinct : flip-path ≡ refl → ⊥
flip-path-distinct p = true≢false
  (sym flip-path-transports-false
  ∙ cong (λ q → transport (cong Carrier q) false) p
  ∙ transportRefl false)
