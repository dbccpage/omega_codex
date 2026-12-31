import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicIntegration.ParabolicSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicIntegration.ProductMeasures

open Matrix MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
  [μ.IsAddHaarMeasure]

instance muM_haar (n l : ℕ) : (muM μ n l).IsAddHaarMeasure := by
  unfold muM
  have : (Measure.pi fun _ : Fin l => μ).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
  infer_instance

variable {i l : ℕ}

def ρd (i : ℕ) (d : Fin l → Fin l → K) : ℝ≥0∞ := ENNReal.ofReal (‖(of d).det‖ ^ i)

theorem det_cont {n : ℕ} : Continuous fun d : Fin n → Fin n → K => (of d).det := continuous_id.matrix_det

theorem ρd_cont : Continuous (ρd (K := K) (l := l) i) :=
  ENNReal.continuous_ofReal.comp ((continuous_norm.comp det_cont).pow i)

def WeightedMatrixMeasure (i l : ℕ) : Measure (Fin l → Fin l → K) := (muM μ l l).withDensity (ρd i)

instance IsLocallyFiniteMeasure_weightedMatrix : IsLocallyFiniteMeasure (WeightedMatrixMeasure μ i l) := by
  unfold WeightedMatrixMeasure ρd
  exact IsLocallyFiniteMeasure.withDensity_ofReal ((continuous_norm.comp det_cont).pow i)

instance SigmaFinite_weightedMatrix : SigmaFinite (WeightedMatrixMeasure μ i l) := inferInstance
instance FiniteOnCompacts_weightedMatrix : IsFiniteMeasureOnCompacts (WeightedMatrixMeasure μ i l) := inferInstance

def A' (i l : ℕ) : Measure ((Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K))) :=
  (muM μ i i).prod ((muM μ i l).prod (WeightedMatrixMeasure μ i l))

instance FiniteOnCompacts_auxParabolicMeasure : IsFiniteMeasureOnCompacts (A' μ i l) := by unfold A'; infer_instance

def Φ (x : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K))) : Mx (i + l) K :=
  of.symm (bm x.1 x.2.1 x.2.2)

def Ψ (M : Mx (i + l) K) : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K)) :=
  (bA (of M), (bY (of M), bD (of M)))

theorem Φ_cont : Continuous (Φ (K := K) (i := i) (l := l)) := by
  unfold Φ bm
  have h1 : Continuous fun x : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K)) =>
    (of x.1 : Matrix (Fin i) (Fin i) K) := continuous_fst
  have h2 : Continuous fun x : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K)) =>
    (of x.2.1 : Matrix (Fin i) (Fin l) K) := continuous_fst.comp continuous_snd
  have h3 : Continuous fun x : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K)) =>
    (of x.2.2 : Matrix (Fin l) (Fin l) K) := continuous_snd.comp continuous_snd
  exact (Continuous.matrix_reindex (Continuous.matrix_fromBlocks h1 h2 continuous_const h3) _ _ :)

theorem Ψ_cont : Continuous (Ψ (K := K) (i := i) (l := l)) := by
  unfold Ψ bA bY bD
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;>
    exact continuous_pi fun r => continuous_pi fun c => (continuous_apply _).comp (continuous_apply _)

theorem ΨΦ (t : (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K))) : Ψ (Φ t) = t := by
  simp [Ψ, Φ, bA_bm_eq, upperRightBlock_blockMatrix, lowerRightBlock_blockMatrix]

def lam (i l : ℕ) : Measure (Mx (i + l) K) := (A' μ i l).map Φ

instance lam_fin : IsFiniteMeasureOnCompacts (lam μ i l) := ⟨fun S hS => by
  rw [lam, Measure.map_apply Φ_cont.measurable hS.measurableSet]
  have hsub : Φ ⁻¹' S ⊆ Ψ '' S := fun t ht => ⟨Φ t, ht, ΨΦ t⟩
  exact lt_of_le_of_lt (measure_mono hsub) ((hS.image Ψ_cont).measure_lt_top)⟩

variable {μ}

theorem lam_ne (hu : ∀ n, ∀ᵐ x ∂muM μ n n, IsUnit (of x)) : lam μ i l ≠ 0 := by
  intro h
  have h1 : lam μ i l Set.univ = 0 := by rw [h]; rfl
  rw [lam, Measure.map_apply Φ_cont.measurable MeasurableSet.univ, Set.preimage_univ, A',
    ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod] at h1
  simp only [mul_eq_zero] at h1
  rcases h1 with h1 | h1 | h1
  · exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)) h1
  · exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)) h1
  · rw [WeightedMatrixMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_eq_zero_iff ρd_cont.measurable] at h1
    have : ∀ᵐ d ∂muM μ l l, False := (h1.and (hu l)).mono fun d ⟨h0, hd⟩ => by
      have hdet : (of d).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hd).ne_zero
      have h0' : ENNReal.ofReal (‖(of d).det‖ ^ i) = 0 := h0
      rw [ENNReal.ofReal_eq_zero] at h0'
      exact absurd h0' (not_le.mpr (pow_pos (norm_pos_iff.mpr hdet) i))
    exact NeZero.ne (muM μ l l) (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp this))

end GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
