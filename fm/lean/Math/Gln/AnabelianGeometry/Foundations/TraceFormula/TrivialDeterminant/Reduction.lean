import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Linearity
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.DimensionStatement
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem detTrivial_of_dualCohomologyDimension (hH0 : DualCohomologyDimension) (hK : FrobeniusOperatorPreservesLevel) (hC : InducedDetTrivial) :
    DeterminantTrivialOfNoFixedPlace := by
  intro k F _ _ _ _ p a s C hS S D H hA hD M hM
  obtain ⟨g, hg⟩ := exists_nat_isGenus (ka := k) (K := F) hS.2.2.2.1
  have : FiniteDimensional k (DualCohomologyQuotient k C D) :=
    (hH0 k F hS.2.2.2.1 g hg C hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 D hD).1
  obtain ⟨hadd, hsmul⟩ := frobeniusOperatorLinear_holds k F p a s C hS H
  let L : F →ₗ[k] F :=
    { toFun := grdFr s (p ^ a) H
      map_add' := hadd
      map_smul' := hsmul }
  have hle : riemannRochAddLocalSubmodule k C (-D) ≤ (riemannRochAddLocalSubmodule k C (-D)).comap L := fun f hf => hK k F p a s C hS S D H hA f hf
  have hex : FiniteDimensional k (DualCohomologyQuotient k C D) ∧ ∃ A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D,
      ∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (grdFr s (p ^ a) H f) :=
    ⟨inferInstance, Submodule.mapQ _ _ L hle, fun f => by simp [L]⟩
  unfold grdDet2
  rw [dif_pos hex]
  exact hC k F p a s C hS S D H hA hD M hM _ hex.2.choose_spec

end G
end PadicSections
