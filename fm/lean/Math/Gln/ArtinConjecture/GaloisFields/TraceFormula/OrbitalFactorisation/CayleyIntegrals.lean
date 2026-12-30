import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.LocalFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical ComplexConjugate ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

theorem uT0_cayley {K : Type} [Field K] {N : ℕ} (y : QL.Tri N → K) :
    QL.uT0 (cay y) = (QL.uT0 (-y))⁻¹ * QL.uT0 y := by
  have h1 : (QL.uT0 (-y))⁻¹ = NeumannSeriesInverse (fun i j hh => (-y) ⟨(i, j), hh⟩) := inv_unitriangularOfEntries_eq_neumannSeriesInverse _
  have hM : IsUpperUnitriangular ((QL.uT0 (-y))⁻¹ * QL.uT0 y) := by
    rw [h1]; exact mul_isUpperUnitriangular (isUpperUnitriangular_NS _) (isUpperUnitriangular_UT _)
  exact UT_entries_of_isUpperUnitriangular hM

theorem uT0_cayley_inv {K : Type} [Field K] {N : ℕ} (y : QL.Tri N → K) :
    (QL.uT0 (cay y))⁻¹ = (QL.uT0 y)⁻¹ * QL.uT0 (-y) := by
  rw [uT0_cayley, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv]
  show IsUnit (UnitriangularOfEntries₂ _).det
  rw [det_unitriangularOfEntries]; exact isUnit_one

theorem cayley_apply_superdiagonal {K : Type} [Field K] {N : ℕ} (y : QL.Tri N → K) (p : QL.Tri N) (h : p.1.1.val + 1 = p.1.2.val) :
    cay y p = y p + y p := by
  have h1 : (QL.uT0 (-y))⁻¹ = NeumannSeriesInverse (fun i j hh => (-y) ⟨(i, j), hh⟩) := inv_unitriangularOfEntries_eq_neumannSeriesInverse _
  show ((QL.uT0 (-y))⁻¹ * QL.uT0 y) p.1.1 p.1.2 = _
  rw [h1]
  show ((NeumannSeriesInverse fun i j hh => (-y) ⟨(i, j), hh⟩) * UnitriangularOfEntries₂ (fun i j hh => y ⟨(i, j), hh⟩)) p.1.1 p.1.2 = _
  rw [mul_super (isUpperUnitriangular_NS _) (isUpperUnitriangular_UT _) _ _ h.symm, NS_apply_superdiagonal _ _ _ h.symm]
  simp only [UnitriangularOfEntries₂, of_apply]
  rw [if_neg (fun e => by rw [e] at h; omega), dif_pos p.2]
  show -(-y p) + y p = _
  rw [neg_neg]

theorem superdiagonalSum_cayley {K : Type} [Field K] {N : ℕ} (y : QL.Tri N → K) : superdiagonalEntrySum (cay y) = superdiagonalEntrySum y + superdiagonalEntrySum y := by
  unfold superdiagonalEntrySum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact cayley_apply_superdiagonal y _ h
  · rw [add_zero]

theorem pi_smul {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (c : ℝ≥0) :
    Measure.pi (fun _ : ι => c • μ) = (c ^ Fintype.card ι) • Measure.pi fun _ : ι => μ := by
  haveI : SigmaFinite (c • μ) := inferInstance
  refine Measure.pi_eq (μ := fun _ : ι => c • μ) fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  push_cast; ring

end ArtinGaloisProofs.LocalOrbitalIntegrals
