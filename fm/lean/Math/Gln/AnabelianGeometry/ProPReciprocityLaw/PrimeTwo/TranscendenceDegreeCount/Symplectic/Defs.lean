import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Matrix ProP.Family ProP.Count

variable {g : ℕ} {R : Type} [CommRing R]

def HasMultiplier (u : Mat (g + g) R) (χ : R) : Prop := uᵀ * riemannForm R g * u = χ • riemannForm R g

def symplecticTransvection (v : Fin (g + g) → R) (a : R) : Mat (g + g) R :=
  1 + a • (vecMulVec v v * riemannForm R g)

def TransvectionsGenerate : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, ∀ (R : Type) [CommRing R] [IsLocalRing R] (u : Mat (g + g) R), HasMultiplier u 1 →
    ∃ (v : Fin k → Fin (g + g) → R) (a : Fin k → R),
      u = (List.ofFn fun x => symplecticTransvection (v x) (a x)).prod

end MainClauses.AnabelianReciprocity.ProP.Two.Count
