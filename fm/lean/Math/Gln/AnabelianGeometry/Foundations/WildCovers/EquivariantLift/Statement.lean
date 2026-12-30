import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.DeckTransformation

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def WildCharactersCommutantModP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    WildOut p g k ρ χ q m m0 Dt ζ P d κ w → NoMapToPrimitivePartModP ρ P Dt q m

end Y
end PadicSections
