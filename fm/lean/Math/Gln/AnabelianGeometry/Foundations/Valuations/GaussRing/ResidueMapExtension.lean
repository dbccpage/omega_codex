import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueMapStatement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueFieldAlgebraic

noncomputable section

namespace PadicSections
namespace G

open ResidueMapLocalExtension ResidueFieldAlgebraicExtension

theorem residueMapExtendsToClosedField_holds : ResidueMapExtendsToClosedField := by
  intro L M Ω _ _ _ _ _ _ Ot ρ hm w hw
  let ψ : IsLocalRing.ResidueField Ot →+* Ω := Ideal.Quotient.lift (IsLocalRing.maximalIdeal Ot) ρ hm
  letI : Algebra (IsLocalRing.ResidueField Ot) (IsLocalRing.ResidueField w) := (iota Ot w hw).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField Ot) Ω := ψ.toAlgebra
  haveI : Algebra.IsAlgebraic (IsLocalRing.ResidueField Ot) (IsLocalRing.ResidueField w) := by
    constructor
    intro xb
    obtain ⟨q, hq, hq0⟩ := isAlgebraic Ot w hw xb
    exact ⟨q, hq, hq0⟩
  let J := IsAlgClosed.lift (R := IsLocalRing.ResidueField Ot) (S := IsLocalRing.ResidueField w) (M := Ω)
  refine ⟨J.toRingHom, fun f hf h => ?_⟩
  have e1 : (⟨algebraMap L M f, h⟩ : w) = phi Ot w hw ⟨f, hf⟩ := rfl
  rw [e1, ← iota_residue]
  have := J.commutes (IsLocalRing.residue Ot ⟨f, hf⟩)
  exact this

end G
end PadicSections
