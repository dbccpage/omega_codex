import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.ExteriorContraction
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Operator
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] loI
theorem zStep_holds : ArtinGalois.ArchimedeanStandardDatum.ZStep := by
  intro E _ _ n _ _ l u Zs Pi y k hc hy hyZ hk
  have : Nonempty (A0 E n).I := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
    exact ⟨⟨w, NumberField.IsTotallyComplex.isComplex w⟩⟩
  exact AutomorphicCohomology.CochainDegreeShift.step _ _ u.harm (AutomorphicCohomology.CentralInvariantVector.zv (n + 1) (A0 E n).I) AutomorphicCohomology.CentralInvariantVector.zv_ne_zero
    (fun k _ => AutomorphicCohomology.CentralInvariantVector.adp_mulVec_zv k) Zs (u.spectralCorrespondence₂.irr Zs Pi hc).1 y hy hyZ k hk
end ArtinGalois.ArchimedeanStandardDatum
