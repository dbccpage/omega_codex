import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.HeckeAdjointScalars
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteDimensionality.ProductLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
open AutomorphicCohomology (standardParabolic matRep coefficientCohomology latticeCoefficientCohomology)
open ArithmeticGroupCohomology (rationalToAdelicGL₅)
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.x2fin
open ArtinGaloisProofs.x2fin

theorem spanned_cohomology_weightModel (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] {Uw S A} (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) :
    Spn M.T (latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) := by
  haveI := M.groupStructure₂
  haveI := M.lgf
  obtain ⟨-, -, -, hL⟩ := ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds Q.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨a', hc, hcoh⟩ := hL M.T M.a
  obtain rfl : a' = M.a' := AutomorphicCohomology.CohomologicalNormalization.act_ext fun t g => by rw [hc, M.ha']
  have hΔ : ∀ x, x ∈ M.u.Γ ↔ x ∈ M.u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (M.n + 1) ∅ := fun x => by simp [standardParabolic]
  obtain ⟨-, e0, e1⟩ := hcoh ∅ M.u.Γ M.Wl M.hWl hΔ
  have hχ : M.L.χ = 1 := by rw [M.hL]; rfl
  have hs : ∀ k, Spn M.T (coefficientCohomology M.a (matRep (M.Wl.comp (standardParabolic Q.K _ ∅).subtype))
      ((rationalToAdelicGL₅ Q.K _).comp (standardParabolic Q.K _ ∅).subtype) k) := fun k => by
    obtain ⟨f⟩ := ArtinGaloisProofs.t5_a2i.coh_top AutomorphicCohomology.cohIso_holds M.a M.Wl k
    exact (finitelySpanned_cohomology_productLevel M.u M.a hχ M.S0 M.hLev M.Wl k).of_equiv f
  cases i with
  | zero =>
    obtain ⟨e⟩ := e0
    exact (hs 0).of_equiv e
  | succ k =>
    obtain ⟨e⟩ := e1 k
    exact ((hs (k + 1)).prod (hs k)).of_equiv e

end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.x2fin

namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
open ArtinGalois.HarmonicCochainModel
theorem x2FinL_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.X2FinL := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.X2FinL
  intro _ Q _ Uw S A M i
  obtain ⟨m, v, hv⟩ := ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.x2fin.spanned_cohomology_weightModel Q M i
  exact ⟨m, v, fun x _ => hv x⟩
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
