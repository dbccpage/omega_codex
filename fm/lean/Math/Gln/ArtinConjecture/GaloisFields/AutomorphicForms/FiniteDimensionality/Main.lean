import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteDimensionality.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.EigenclassPairing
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
namespace ArtinGaloisProofs.x2fin

theorem finitelySpanned_model_cohomology {B : Base} (D : Datum B) {Uw S A} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (i : ℕ) :
    Spn M.T (latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) := by
  haveI := M.groupStructure₂
  haveI := M.lgf
  obtain ⟨-, -, -, hL⟩ := ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds D.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨a', hc, hcoh⟩ := hL M.T M.a
  obtain rfl : a' = M.a' := AutomorphicCohomology.CohomologicalNormalization.act_ext fun t g => by rw [hc, M.ha']
  have hΔ : ∀ x, x ∈ M.u.Γ ↔ x ∈ M.u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (M.n + 1) ∅ := fun x => by simp [standardParabolic]
  obtain ⟨-, e0, e1⟩ := hcoh ∅ M.u.Γ M.Wl M.hWl hΔ
  have hχ : M.L.χ = 1 := by rw [M.hL]; rfl
  have hs : ∀ k, Spn M.T (coefficientCohomology M.a (matRep (M.Wl.comp (standardParabolic D.K _ ∅).subtype))
      ((rationalToAdelicGL₅ D.K _).comp (standardParabolic D.K _ ∅).subtype) k) := fun k => by
    obtain ⟨f⟩ := ArtinGaloisProofs.t5_a2i.coh_top AutomorphicCohomology.cohIso_holds M.a M.Wl k
    exact (finitelySpanned_cohomology_productLevel M.u M.a hχ M.S0 M.hLev M.Wl k).of_equiv f
  cases i with
  | zero =>
    obtain ⟨e⟩ := e0
    exact (hs 0).of_equiv e
  | succ k =>
    obtain ⟨e⟩ := e1 k
    exact ((hs (k + 1)).prod (hs k)).of_equiv e

end ArtinGaloisProofs.x2fin

namespace ArtinGalois.HarmonicCochainModel
theorem modelPart_finiteDimensional_holds : ArtinGalois.HarmonicCochainModel.CuspidalPartFiniteDimensional := by
  unfold ArtinGalois.HarmonicCochainModel.CuspidalPartFiniteDimensional
  intro _ B D Uw S A M i
  obtain ⟨m, v, hv⟩ := ArtinGaloisProofs.x2fin.finitelySpanned_model_cohomology D M i
  exact ⟨m, v, fun x _ => hv x⟩
end ArtinGalois.HarmonicCochainModel
