import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.MatrixLattices

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl ordAt muAt intAt)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem top_box (E : Fin n → Fin n → ℝ) : IsCompact {x : Mv n v | of x ∈ box v E} ∧ IsOpen {x : Mv n v | of x ∈ box v E} := by
  have : {x : Mv n v | of x ∈ box v E} = Set.univ.pi fun a => Set.univ.pi fun b => Metric.closedBall 0 (q v ^ (E a b / n + b.val - a.val)) := by
    ext x; simp [box]
  rw [this]
  exact ⟨isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _, isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ (Real.rpow_pos_of_pos q0 _).ne'⟩

theorem step (E : Fin n → Fin n → ℝ) : RamanujanBound.Change.IsStep (one v E) := by
  obtain ⟨h1, h2⟩ := top_box (v := v) E
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro h1 fun x hx => ite_eq_right hx⟩
  by_cases hx : of x ∈ box v E
  · filter_upwards [h2.mem_nhds hx] with y hy using (ite_eq_left hy).trans (ite_eq_left hx).symm
  · filter_upwards [h1.isClosed.isOpen_compl.mem_nhds hx] with y hy using (ite_eq_right hy).trans (ite_eq_right hx).symm

theorem ex_norm (m : ℤ) : ∃ t : v.adicCompletion k, ‖t‖ = q v ^ m := by
  obtain ⟨t, ht⟩ := v.valuedAdicCompletion_surjective k (WithZero.exp m)
  have h0 : t ≠ 0 := by rintro rfl; simp at ht; exact WithZero.exp_ne_zero ht.symm
  exact ⟨t, ((Arcs.LocalZetaIntegralTheory.ord_iff' h0 (-m)).1 ((Arcs.LocalZetaIntegralTheory.ord_iff h0 _).2 (by rwa [neg_neg]))).trans (by rw [neg_neg]; rfl)⟩

theorem floor_dual (a b : Fin n) : ⌊HereditaryOrderPowerBound (1 - n) a b / n + b.val - a.val⌋ = -⌊HereditaryOrderPowerBound 0 b a / n + a.val - b.val⌋ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 a.pos.ne'
  rw [show HereditaryOrderPowerBound (1 - n) a b / n + b.val - a.val = ((a.val - b.val - 1 : ℤ) : ℝ) / n + (b.val + 1 : ℕ) - a.val by unfold HereditaryOrderPowerBound; push_cast; field_simp; ring,
    show HereditaryOrderPowerBound 0 b a = ((b.val - a.val : ℤ) : ℝ) by simp [HereditaryOrderPowerBound], floor_eq _ (by omega) (by omega), floor_eq _ (by omega) (by omega)]
  split_ifs <;> omega

theorem fourierTransform_indicator_iwahoriOrder (hs : RamanujanBound.Change.SelfDual (RamanujanBound.Change.localAdditiveCharacter₂ 1 v)) : ∃ c ≠ (0 : ℂ), ft (one v (HereditaryOrderPowerBound (n := n) 0)) = fun y => c * one v (HereditaryOrderPowerBound (1 - n)) y := by
  obtain ⟨h1, h2⟩ := top_box (v := v) (HereditaryOrderPowerBound (n := n) 0)
  have : (volume : Measure (Mv n v)).IsOpenPosMeasure := @Measure.pi.isOpenPosMeasure _ _ _ _ _ _ _ fun _ => Measure.pi.isOpenPosMeasure _
  refine ⟨volume.real {x : Mv n v | of x ∈ box v (HereditaryOrderPowerBound 0)}, Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos
    (h2.measure_ne_zero _ ⟨0, fun a b => by simpa using Real.rpow_nonneg q0.le _⟩) h1.measure_lt_top.ne).ne', funext fun y => ?_⟩
  by_cases hy : of y ∈ box v (HereditaryOrderPowerBound (1 - n))
  · rw [one, ite_eq_left hy, ← Complex.real_smul, ← integral_indicator_const _ h2.measurableSet, ft]
    congr 1; funext x
    by_cases hx : of x ∈ box v (HereditaryOrderPowerBound 0)
    · have h := box_mul (F := HereditaryOrderPowerBound (1 - n)) (fun _ _ _ => le_of_eq (by unfold HereditaryOrderPowerBound; push_cast; ring)) hx hy
      have : ‖-(of x * of y).trace‖ ≤ 1 := by
        rw [norm_neg, Matrix.trace]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ => ?_
        simpa [floor_dual, HereditaryOrderPowerBound] using (floor_dual a a ▸ (norm_le_floor _ _).1 (h a a) :)
      have := (hs _).2 this 1 (by simp)
      rw [one_mul] at this
      rw [one, ite_eq_left hx, Set.indicator_of_mem (show x ∈ {x : Mv n v | of x ∈ box v (HereditaryOrderPowerBound 0)} from hx), Arcs.FinitePlaceFourierBounds.psi_eq, this, one_mul]
    · rw [one, ite_eq_right hx, Set.indicator_of_notMem (show x ∉ {x : Mv n v | of x ∈ box v (HereditaryOrderPowerBound 0)} from hx), zero_mul]
  rw [one, ite_eq_right hy, mul_zero]
  by_contra h
  refine hy fun a b => ?_
  obtain ⟨t, ht⟩ := ex_norm (v := v) ⌊HereditaryOrderPowerBound 0 b a / n + a.val - b.val⌋
  rw [norm_le_floor, floor_dual, _root_.zpow_neg, ← one_div, le_div_iff₀' (zpow_pos q0 _), ← ht, ← norm_mul]
  refine (hs _).1 fun u hu => ?_
  let d : Mv n v := Pi.single b (Pi.single a (-(u * t)))
  have hd : ∀ i j, ‖d i j‖ ≤ q v ^ (HereditaryOrderPowerBound 0 i j / n + j.val - i.val) := fun i j => by
    by_cases e : i = b ∧ j = a
    · obtain ⟨rfl, rfl⟩ := e
      rw [norm_le_floor, ← ht]
      simpa [d] using mul_le_of_le_one_left (norm_nonneg t) hu
    · have : d i j = 0 := by simp only [d, Pi.single_apply, ite_apply, Pi.zero_apply]; split_ifs <;> tauto
      simpa [this] using Real.rpow_nonneg q0.le _
  refine (mul_eq_right₀ h).1 (Eq.symm ?_)
  rw [ft, ← integral_const_mul, ← integral_add_right_eq_self _ d]
  congr 1; funext x
  have : of (x + d) ∈ box v (HereditaryOrderPowerBound 0) ↔ of x ∈ box v (HereditaryOrderPowerBound 0) := forall₂_congr fun i j => ⟨fun h => by
    have := IsUltrametricDist.norm_add_le_max (x i j + d i j) (-d i j); simp only [add_neg_cancel_right, norm_neg] at this
    exact this.trans (max_le h (hd i j)), fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (hd i j))⟩
  have e : (of d * of y).trace = -(u * t) * y a b := by simp [Matrix.trace, Matrix.mul_apply, d, Pi.single_apply, ite_apply]
  simp only [one, this, Arcs.FinitePlaceFourierBounds.psi_eq]
  rw [mul_left_comm, ← AddChar.map_add_eq_mul, ← of_add_of, add_mul, trace_add, e]
  congr 2; rw [of_apply]; ring

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
