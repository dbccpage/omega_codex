import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.JacquetFunctional

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂

theorem peak {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [ν.IsOpenPosMeasure] {B c : X → ℝ} {r : ℝ} {x₀ : X}
    (hB : Integrable B ν) (hc : Continuous c) (c0 : ∀ x, 0 ≤ c x) (c1 : ∀ x, c x ≤ 1) (r0 : 0 ≤ r) (hr : r < c x₀) (pos : ∀ x, r < c x → 0 < B x) :
    ¬ ∀ A : ℕ, ∫ x, c x ^ A * B x ∂ν = 0 := by
  intro h
  obtain ⟨s, rs, sc⟩ := exists_between hr
  have s0 : 0 < s := r0.trans_lt rs
  have o : IsOpen {x | s < c x} := isOpen_lt continuous_const hc
  have P : 0 < ∫ x in {x | s < c x}, B x ∂ν := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' o.measurableSet).2 (.of_forall fun x hx => (pos x (rs.trans hx)).le)) hB.integrableOn]
    exact (o.measure_pos ν ⟨x₀, sc⟩).trans_le (measure_mono fun x hx => ⟨(pos x (rs.trans hx)).ne', hx⟩)
  have Q : ∀ A : ℕ, ∫ x in {x | s < c x}, B x ∂ν ≤ (r / s) ^ A * ∫ x, |B x| ∂ν := fun A => by
    have i : Integrable (fun x => c x ^ A * B x) ν :=
      hB.bdd_mul (c := 1) (hc.pow A).aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_of_nonneg (pow_nonneg (c0 x) A)]; exact pow_le_one₀ (c0 x) (c1 x))
    rw [← integral_indicator o.measurableSet, ← add_zero (_ * _), ← mul_zero (s ^ A)⁻¹, ← h A, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hB.abs.const_mul _) (i.const_mul _)]
    refine integral_mono (hB.indicator o.measurableSet) ((hB.abs.const_mul _).add (i.const_mul _)) fun x => ?_
    have e : (s ^ A)⁻¹ * (c x ^ A * B x) = (c x / s) ^ A * B x := by rw [div_pow]; ring
    have n : 0 ≤ (r / s) ^ A * |B x| := by positivity
    have n' : 0 ≤ (c x / s) ^ A := pow_nonneg (div_nonneg (c0 x) s0.le) A
    simp only [e, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hx
    · nlinarith [pos x (rs.trans hx), one_le_pow₀ (n := A) ((one_le_div s0).2 hx.le)]
    · rcases lt_or_ge r (c x) with hx | hx
      · nlinarith [pos x hx]
      · have : (c x / s) ^ A ≤ (r / s) ^ A := pow_le_pow_left₀ (div_nonneg (c0 x) s0.le) (by gcongr) A
        nlinarith [neg_abs_le (B x), abs_nonneg (B x)]
  have T := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg r0 s0.le) ((div_lt_one s0).2 rs)).mul_const (∫ x, |B x| ∂ν)
  rw [zero_mul] at T
  exact (ge_of_tendsto' T Q).not_gt P

variable {m : ℕ}

theorem peak' {μ : Measure ℝ} (hμ : IsSelfDualMeasure μ) (h : GL (Fin m) ℝ) {B : (Fin m → ℝ) → ℂ} (hB : Integrable B (Measure.pi fun _ => μ)) (cB : Continuous B)
    (H : ∀ A : ℕ, ∫ x, ((nx (x ᵥ* h.val))⁻¹ : ℝ) ^ A * B x ∂(Measure.pi fun _ => μ) = 0) : B 0 = 0 := by
  have := hμ.1
  by_contra h0
  have n1 : ∀ y : Fin m → ℝ, 1 ≤ nx y := fun y => le_add_of_nonneg_right (by positivity)
  have c : Continuous fun y : Fin m → ℝ => (B (y ᵥ* h⁻¹.val) / B 0).re := by fun_prop
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simp [h0])))
  refine peak (Measure.pi fun _ => μ) (B := fun x => (B x / B 0).re) (c := fun x => (nx (x ᵥ* h.val))⁻¹) (r := (1 + ε ^ 2)⁻¹) (x₀ := 0) (hB.div_const _).re
    (Continuous.inv₀ (by unfold nx; fun_prop) fun x => (one_pos.trans_le (n1 _)).ne') (fun x => inv_nonneg.2 (zero_le_one.trans (n1 _))) (fun x => inv_le_one_of_one_le₀ (n1 _))
    (by positivity) (by simpa [nx] using inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_pos ε0] : 1 < 1 + ε ^ 2)) (fun x hx => ?_) fun A => ?_
  · rw [inv_lt_inv₀ (by positivity) (one_pos.trans_le (n1 _)), nx, add_lt_add_iff_left] at hx
    have := hε (y := x ᵥ* h.val) (by
      rw [dist_zero_right, pi_norm_lt_iff ε0]
      exact fun i => lt_of_pow_lt_pow_left₀ 2 ε0.le ((Finset.single_le_sum (f := fun i => ‖(x ᵥ* h.val) i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)).trans_lt hx))
    rwa [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one] at this
  · have i : Integrable (fun x => (((nx (x ᵥ* h.val))⁻¹ : ℝ) : ℂ) ^ A * B x) (Measure.pi fun _ => μ) :=
      hB.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by unfold nx; fun_prop)) (.of_forall fun x => by
        rw [norm_pow, norm_real, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (n1 _)))]
        exact pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans (n1 _))) (inv_le_one_of_one_le₀ (n1 _)))
    have := integral_re (i.div_const (B 0))
    rw [integral_div, H A, zero_div, map_zero] at this
    refine Eq.trans (congrArg _ (funext fun x => ?_)) this
    rw [mul_div_assoc, ← ofReal_pow]; exact (re_ofReal_mul ..).symm

theorem lastRow_conj_unipotent_mul_diag (k h : GL (Fin m) ℝ) (x : Fin m → ℝ) : JacquetFunctionals.nv (up m.le_succ k * sg (m + 1) * ur x * ((sg (m + 1))⁻¹ * up m.le_succ h)) = nx (x ᵥ* h.val) := by
  obtain ⟨u1, -, -, u4, u5, -, u7⟩ := s_JacquetFunctionals_firstRowUnipotentEntries ℝ m
  have e : up m.le_succ k * sg (m + 1) * ur x * ((sg (m + 1))⁻¹ * up m.le_succ h) = up m.le_succ k * (sg (m + 1) * ur x * (sg (m + 1))⁻¹ * up m.le_succ h) := by
    simp only [mul_assoc]
  have r : ∀ c, (sg (m + 1) * ur x * (sg (m + 1))⁻¹ * up m.le_succ h).val (Fin.last m) c = ∑ d, x d * (up m.le_succ h).val d.castSucc c + (up m.le_succ h).val (Fin.last m) c := fun c => by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [u4, u5, u7, u1]
    simp [(Fin.succ_ne_zero _).symm]
  open OpenCellRestriction in
  simp only [JacquetFunctionals.nv, e, JacquetRestrictionBound.up_last, r, Fin.sum_univ_castSucc, up_cc, up_cl, up_lc, upperBlock_apply_last_last, nx]
  simp [add_comm, vecMul, dotProduct]

theorem lam_congr {μ : Measure ℝ} (hμ : IsSelfDualMeasure μ) {L M : List CharacterEntry} (h : ∀ i < m, M.getD i 0 = L.getD i 0) : lam (n := m) μ 1 M = lam μ 1 L := by
  rw [(isLam hμ m).nrm M, (isLam hμ m).nrm L]
  exact congrArg _ (congrArg List.ofFn (funext fun i => by rw [h i i.2]))

theorem lowered (h4 : St_down) {μ : Measure ℝ} (hμ : IsSelfDualMeasure μ) {L e} {s : GL (Fin (m + 1)) ℝ → ℂ} (hs : Sph L e s) (ap : ∀ A, Apart (m + 1) L (2 * A + 1)) (h0 : Wf μ 1 L s = 0) (A : ℕ) :
    ∃ M : List CharacterEntry, (∀ i < m, M.getD i 0 = L.getD i 0) ∧ (M.getD m 0).2 = (L.getD m 0).2 - 2 * A ∧
      Sph M e (fun g => s g / JacquetFunctionals.nv g ^ A) ∧ Wf μ 1 M (fun g => s g / JacquetFunctionals.nv g ^ A) = 0 := by
  induction A with
  | zero => exact ⟨L, fun _ _ => rfl, by simp, by simpa using hs, by simpa using h0⟩
  | succ A ih =>
    obtain ⟨M, m1, m2, m3, m4⟩ := ih
    obtain ⟨-, -, -, l1, l2, -⟩ := jacquetFunctionals_lst_holds m M 0 0 (0, -2) 0
    obtain ⟨d1, d2⟩ := h4 μ m M e _ hμ m3
    simp only [pow_succ, ← div_div]
    refine ⟨_, fun i hi => (l2 i hi).trans (m1 i hi), by rw [l1, Prod.snd_add, m2]; push_cast; ring, d1, d2 (fun j hj i hi e => ?_) m4⟩
    rw [m1 i (by omega)] at e
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · exact ap A j hj i hi (by rw [m2] at e; push_cast at e ⊢; linear_combination e)
    · exact ap 0 j hj i hi (by rw [m1 j hj'] at e; exact e)

end GeneralLinearForms.Least
