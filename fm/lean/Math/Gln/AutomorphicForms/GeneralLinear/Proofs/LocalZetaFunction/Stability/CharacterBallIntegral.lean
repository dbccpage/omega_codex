import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.NearIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.BallIndicator
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalZetaOperator.Level

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaStability
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (kl_of kl_inv)
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (chr_cont continuous_of_Lj_id)
open GeneralLinearForms.Proofs₂.EisensteinSectionLevel (neu eb)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem kap (hB : AdeleComponentProperties k) {t : v.adicCompletion k} (t1 : ‖t‖ < 1) (z : Mx n (v.adicCompletion k)) (hz : ‖z‖ ≤ ‖t‖) :
    ∃ κ ∈ PrincipalCongruenceSubgroup₉ v n t, κ.val = 1 + of z := by
  have hz' := (nle z (norm_nonneg _)).1 hz
  obtain ⟨Z, z1, z2, _, z4⟩ := neu hB (-(of z)) ‖t‖ (norm_nonneg _) t1 (fun a b => by simpa using hz' a b)
  rw [sub_neg_eq_add] at z1 z2
  refine ⟨⟨1 + of z, Z, z1, z2⟩, kl_of hB t _ ‖t‖ t1.le le_rfl (fun a b => ?_) (fun a b => z4 a b), rfl⟩
  simpa using hz' a b

theorem kl_inv_mem (hB : AdeleComponentProperties k) {t : v.adicCompletion k} {κ : GL (Fin n) (v.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ v n t) : κ⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t :=
  ⟨(KO v n).inv_mem h.1, kl_inv hB t κ h⟩

theorem extendZero_mul_right {K : Type} [NormedField K] (f : GL (Fin n) K → ℂ) (κ : GL (Fin n) K) (x : Mx n K) :
    ex0 f (of.symm (of x * κ.val)) = ex0 (fun y => f (y * κ)) x := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · have h' : IsUnit (of (of.symm (of x * κ.val))) := h.mul κ.isUnit
    rw [dif_pos h, dif_pos h']
    congr 1
    exact Units.ext rfl
  · have h' : ¬ IsUnit (of (of.symm (of x * κ.val))) := fun hh => h ((Units.isUnit_mul_units _ κ).1 hh)
    rw [dif_neg h, dif_neg h']

def Tr {K : Type} [NormedField K] (κ : GL (Fin n) K) : Mx n K ≃ₜ Mx n K :=
  { toFun := fun x => of.symm (of x * κ.val)
    invFun := fun x => of.symm (of x * κ⁻¹.val)
    left_inv := fun x => by
      show of.symm (of x * κ.val * κ⁻¹.val) = x
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
    right_inv := fun x => by
      show of.symm (of x * κ⁻¹.val * κ.val) = x
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
    continuous_toFun := by
      show Continuous fun x : Matrix (Fin n) (Fin n) K => x * κ.val
      exact continuous_id.matrix_mul continuous_const
    continuous_invFun := by
      show Continuous fun x : Matrix (Fin n) (Fin n) K => x * κ⁻¹.val
      exact continuous_id.matrix_mul continuous_const }

theorem chi_le (hB : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : Chr χ ρ) (x : v.adicCompletion k) : ‖χ x‖ ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : v.adicCompletion k) ‖x‖).exists_bound_of_continuousOn (chr_cont h).continuousOn
  have h1 : ∀ m : ℕ, ‖(m : v.adicCompletion k) * x‖ ≤ ‖x‖ ∧ χ ((m : v.adicCompletion k) * x) = χ x ^ m := by
    intro m
    induction m with
    | zero => simpa using h.one 0 (by simpa using h.pos.le)
    | succ m ih =>
      have e : ((m + 1 : ℕ) : v.adicCompletion k) * x = (m : v.adicCompletion k) * x + x := by push_cast; ring
      rw [e]
      exact ⟨(((hB.nrm v _).2.2 _).2).trans (max_le ih.1 le_rfl), by rw [h.add, ih.2, pow_succ]⟩
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop C).exists
  have := hC _ (by simpa using (h1 m).1 : (m : v.adicCompletion k) * x ∈ Metric.closedBall 0 ‖x‖)
  rw [(h1 m).2, norm_pow] at this
  exact absurd this (not_le.2 hm)

theorem vol_pos [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    0 < (muM μ n n).real (Metric.closedBall (0 : Mx n (v.adicCompletion k)) r) := by
  have j0 : (Measure.pi fun _ : Fin n => μ).IsOpenPosMeasure := inferInstance
  have j1 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i1 : (muM μ n n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  have i3 : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ 0 hr).ne' (isCompact_closedBall _ _).measure_lt_top.ne

theorem fin_bd [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {D : Set (Mx n (v.adicCompletion k))}
    (h : Bornology.IsBounded D) : muM μ n n D < ⊤ := by
  have i3 : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  exact h.measure_lt_top

theorem inner0 (hB : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {χ : v.adicCompletion k → ℂ} {ρ : ℝ}
    (h : Chr χ ρ) {t : v.adicCompletion k} (t0 : t ≠ 0) (x : Mx n (v.adicCompletion k)) (hx : ρ < ‖t‖ * ‖x‖) (c : ℂ) :
    ∫ z in Metric.closedBall (0 : Mx n (v.adicCompletion k)) ‖t‖, c * χ (of x * of z).trace ∂muM μ n n = 0 := by
  have i0 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := inferInstance
  have i2 : (muM μ n n).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  have tp : 0 < ‖t‖ := norm_pos_iff.2 t0
  obtain ⟨a, b, hab⟩ : ∃ a b, ρ < ‖t * x a b‖ := by
    by_contra hc
    have : ‖x‖ ≤ ρ / ‖t‖ := (nle x (div_nonneg h.pos.le tp.le)).2 fun a b => by
      by_contra h2
      rw [not_le, div_lt_iff₀ tp] at h2
      exact hc ⟨a, b, by rw [norm_mul, mul_comm]; exact h2⟩
    rw [le_div_iff₀ tp, mul_comm] at this
    exact absurd hx (not_lt.2 this)
  obtain ⟨s, hs, hne⟩ := h.non _ hab
  let z0 : Mx n (v.adicCompletion k) := of.symm (Matrix.single b a (t * s))
  have hz0 : ‖z0‖ ≤ ‖t‖ := (nle _ tp.le).2 fun a' b' => by
    show ‖Matrix.single b a (t * s) a' b'‖ ≤ ‖t‖
    rw [Matrix.single_apply]
    split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_right tp.le hs
    · simpa using tp.le
  have etr : (of x * of z0).trace = t * x a b * s := by
    show (of x * Matrix.single b a (t * s)).trace = _
    rw [Matrix.trace_mul_single]; simp; ring
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine orth _ _ z0 (χ (t * x a b * s)) hne fun z => ?_
  have e2 : (of x * of (z + z0)).trace = (of x * of z).trace + t * x a b * s := by
    rw [← etr, ← Matrix.trace_add, ← mul_add]; rfl
  by_cases hz : ‖z‖ ≤ ‖t‖
  · rw [Set.indicator_of_mem (by simpa using (norm_add_le_iff_of_norm_le hB tp.le hz0).2 hz), Set.indicator_of_mem (by simpa using hz), e2, h.add]; ring
  · rw [Set.indicator_of_notMem (by simpa using fun hh => hz ((norm_add_le_iff_of_norm_le hB tp.le hz0).1 hh)), Set.indicator_of_notMem (by simpa using hz), mul_zero]

end GeneralLinearForms.Proofs₂.LocalZetaStability
