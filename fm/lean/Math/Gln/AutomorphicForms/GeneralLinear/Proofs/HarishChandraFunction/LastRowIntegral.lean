import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.LastRowWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CompactAverages.Averaging
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BruhatCell.MinorBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.RootCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral GeneralLinearForms.ReductionTheory Metric

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem exists_entryBound_of_isCompact (C : Set (GL (Fin n) K)) (hC : IsCompact C) : ∃ r : ℝ, 0 < r ∧ ∀ g ∈ C, HasEntriesBoundedBy r g := by
  have hc : Continuous (AdaptedFunctions.sz : GL (Fin n) K → ℝ) := by
    unfold AdaptedFunctions.sz
    refine continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => Continuous.add ?_ ?_)
    · exact (Units.continuous_val.matrix_elem a b).norm
    · exact (Units.continuous_coe_inv.matrix_elem a b).norm
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B| + 1, by positivity, fun g hg a b => ?_⟩
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  have h2 := (le_abs_self _).trans (hB g hg)
  have h3 := le_abs_self B
  have := norm_nonneg (g.val a b)
  have := norm_nonneg (g.inv a b)
  unfold AdaptedFunctions.sz at h2
  constructor <;> linarith

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem last_row (y g : GL (Fin (n + 1)) K) (t : Fin (n + 1) → Kˣ) (hy : Uni y) (j : Fin (n + 1)) :
    (y * dg t * g).val (Fin.last n) j = (t (Fin.last n)).val * g.val (Fin.last n) j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · rw [unipotent_mul_diagonal_apply y t hy _ _ le_rfl, if_pos rfl]
  · intro b _ hb
    rw [unipotent_mul_diagonal_apply y t hy _ _ (Fin.le_last b), if_neg (Ne.symm hb), zero_mul]
  · simp

theorem sph (L : LF μ d Kp) (ν : Measure (GL (Fin (n + 1)) K)) (a : ℝ) (hν : IsHaarProbabilityOn (Kp (n + 1)) ν) (ha0 : 0 ≤ a) (ha : a < d) :
    ∫⁻ κ, ENNReal.ofReal (∏ j, ‖κ.inv (Fin.last n) j‖) ^ (-a) ∂ν < ⊤ := by
  have := nuH L (n + 1)
  have := nuR L (n + 1)
  have := hν.prob
  have hF : Measurable fun g : GL (Fin (n + 1)) K => lr a (e g) := (lr_meas a).comp me.measurable
  have e0 : ∫⁻ κ, ENNReal.ofReal (∏ j, ‖κ.inv (Fin.last n) j‖) ^ (-a) ∂ν = ∫⁻ κ, lr a (e κ) ∂ν := by
    rw [← HaarInversionInvariance.nu_inv hν _ hF]
    refine lintegral_congr fun κ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    exact (ENNReal.prod_rpow_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top) _).symm
  rw [e0]
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : GL (Fin (n + 1)) K)
  have hS : IsCompact (V * (Kp (n + 1) : Set _)) := hV.mul (L.cpt _).1
  obtain ⟨r, r0, hr⟩ := exists_entryBound_of_isCompact _ hS
  obtain ⟨c, hc, h1⟩ := nu_le L _ hS
  have h2 := lt_of_le_of_lt (h1 _ (lr_meas a)) (ENNReal.mul_lt_top hc.lt_top (box L a ha0 ha _ (hS.image emb.continuous)))
  rw [avg hν _ _ hS.measurableSet (mul_mem_set_mul_subgroup_iff _ _) _ hF] at h2
  set M : ℝ≥0∞ := (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r) ^ (-a)) ^ (n + 1) with hM
  have h3 : ∀ x ∈ V * (Kp (n + 1) : Set _), M * ∫⁻ κ, lr a (e κ) ∂ν ≤ ∫⁻ κ, lr a (e (x * κ)) ∂ν := by
    intro x hx
    obtain ⟨y, t, κ', hy, hκ', rfl, ht⟩ := L.iw _ x r (hr x hx)
    have e2 : ∫⁻ x, lr a (e (κ' * x)) ∂ν = ∫⁻ x, lr a (e x) ∂ν := by
      conv_rhs => rw [← (hν.inv _ hκ').1]
      rw [lintegral_map hF (continuous_const_mul _).measurable]
    rw [← e2, ← lintegral_const_mul (f := fun x => lr a (e (κ' * x))) _ (hF.comp (continuous_const_mul κ').measurable)]
    refine lintegral_mono fun κ => ?_
    have e3 : M = ∏ _j : Fin (n + 1), ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * r) ^ (-a) := by simp [hM]
    simp only [Function.comp, lr, e3]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun j _ => ?_
    have e4 : e (y * dg t * κ' * κ) (Fin.last n) j = (t (Fin.last n)).val * e (κ' * κ) (Fin.last n) j := by
      rw [mul_assoc _ κ']; exact last_row y _ t hy j
    rw [e4, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (ht _))) ha0)
  have h4 := lt_of_le_of_lt (setLIntegral_mono' hS.measurableSet h3) h2
  rw [setLIntegral_const] at h4
  have h5 : nu d μ (V * (Kp (n + 1) : Set _)) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds _ (mem_of_superset hV1 (Set.subset_mul_left _ (Kp (n + 1)).one_mem))).ne'
  have h6 : M ≠ 0 := pow_ne_zero _ (by
    rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg ha0 ENNReal.ofReal_ne_top))
  exact ENNReal.lt_top_of_mul_ne_top_right (ENNReal.lt_top_of_mul_ne_top_left h4.ne h5).ne h6

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
