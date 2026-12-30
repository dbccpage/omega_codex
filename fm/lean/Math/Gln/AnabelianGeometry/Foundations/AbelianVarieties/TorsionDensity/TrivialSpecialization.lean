import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.TrivialSpecialisation

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def trivialSpecialisation₂ : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := ha.ne_zero
    exact isUnit_iff_ne_zero.mpr (fun h => h0 (by rw [h]; rfl))⟩

theorem trivialSpecialisation₂_to (a : Ω) : (trivialSpecialisation₂ : Sp Ω).SpecializesTo₂ a a := ⟨trivial, rfl⟩

theorem ov_trivialSpecialisation (L : IntermediateField K Ω) : (trivialSpecialisation₂ : Sp Ω).IsSpecializationOver L := fun c _ => trivialSpecialisation₂_to c

end PadicSections.G.TrivialSpecialisation
