import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalZetaCoefficients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FourierSupport

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl ordAt muAt intAt)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

variable (v) in
def box (E : Fin n → Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) (v.adicCompletion k)) := {x | ∀ a b, ‖x a b‖ ≤ q v ^ (E a b / n + b.val - a.val)}
variable (v) in
def one (E : Fin n → Fin n → ℝ) (x : Mv n v) : ℂ := if of x ∈ box v E then 1 else 0
def HereditaryOrderPowerBound (j : ℤ) (a b : Fin n) : ℝ := a.val - b.val - j
def LatticeEntryBound (J : Finset (Fin n)) (a b : Fin n) : ℝ := a.val - b.val - if a ∈ J then 1 else 0

theorem q1 : 1 < q v := lt_of_lt_of_le one_lt_two (Arcs.LocalZetaIntegralTheory.q_two v)
theorem q0 : 0 < q v := one_pos.trans q1

theorem box_mul {E E' F : Fin n → Fin n → ℝ} (h : ∀ a c b, E a c + E' c b ≤ F a b) {x y} (hx : x ∈ box v E) (hy : y ∈ box v E') : x * y ∈ box v F := fun a b => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg (q0 (v := v)).le _) fun c _ => ?_
  rw [norm_mul]
  refine (mul_le_mul (hx a c) (hy c b) (norm_nonneg _) (Real.rpow_nonneg q0.le _)).trans ?_
  rw [← Real.rpow_add q0]
  refine Real.rpow_le_rpow_of_exponent_le q1.le ?_
  have := div_le_div_of_nonneg_right (h a c b) (Nat.cast_nonneg (α := ℝ) n)
  rw [add_div] at this; linarith

theorem norm_le_floor (x : v.adicCompletion k) (s : ℝ) : ‖x‖ ≤ q v ^ s ↔ ‖x‖ ≤ q v ^ ⌊s⌋ := by
  by_cases hx : x = 0
  · simp [hx, Real.rpow_nonneg q0.le, zpow_nonneg q0.le]
  rw [show ‖x‖ = q v ^ (-ordAt x) from Arcs.FinitePlaceFourierBounds.norm_ord hx, zpow_le_zpow_iff_right₀ q1, ← Real.rpow_intCast, Real.rpow_le_rpow_left_iff q1, Int.le_floor]

theorem floor_eq (t : ℤ) (h : -n ≤ t) (h' : t < n) (a b : ℕ) : ⌊(t : ℝ) / n + b - a⌋ = (if t < 0 then -1 else 0) + b - a := by
  rw [Int.floor_sub_natCast, Int.floor_add_natCast, Int.floor_div_natCast, Int.floor_intCast]
  split_ifs with h0
  · rw [Int.ediv_eq_neg_one_of_neg_of_le h0 (by omega)]
  · rw [Int.ediv_eq_zero_of_lt (by omega) h']

theorem box_congr {E E' : Fin n → Fin n → ℝ} (h : ∀ a b, ∃ s t : ℤ, E a b = s ∧ E' a b = t ∧ -n ≤ s ∧ s < n ∧ -n ≤ t ∧ t < n ∧ (s < 0 ↔ t < 0)) :
    box v E = box v E' := Set.ext fun x => forall₂_congr fun a b => by
  obtain ⟨s, t, e, e', h1, h2, h3, h4, h5⟩ := h a b
  rw [norm_le_floor, norm_le_floor _ (E' a b / n + _ - _), e, e', floor_eq s h1 h2, floor_eq t h3 h4]; simp only [h5]

theorem term_le {u y : Fin n → ℝ} {x : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (σ : Equiv.Perm (Fin n))
    (h : ∀ b, ‖x (σ b) b‖ ≤ q v ^ ((u (σ b) - y b) / n + b.val - (σ b).val)) : ‖Equiv.Perm.sign σ • ∏ b, x (σ b) b‖ ≤ q v ^ ((∑ a, u a - ∑ a, y a) / n) := by
  have : ‖Equiv.Perm.sign σ • ∏ b, x (σ b) b‖ = ∏ b, ‖x (σ b) b‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [this]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => h b).trans (le_of_eq ?_)
  rw [← Real.rpow_sum_of_pos q0, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Equiv.sum_comp σ u,
    Equiv.sum_comp σ fun a => (a.val : ℝ), add_sub_cancel_right]

theorem det_le {u y : Fin n → ℝ} {x} (h : x ∈ box v fun a b => u a - y b) : ‖x.det‖ ≤ q v ^ ((∑ a, u a - ∑ a, y a) / n) := by
  rw [det_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg q0.le _) fun σ _ => term_le σ fun b => h _ b

theorem mem_stab {y : Fin n → ℝ} {g : AdicGeneralLinear v n} : g ∈ stab v y ↔ ‖g.val.det‖ = 1 ∧ g.val ∈ box v fun a b => y a - y b := Iff.rfl
theorem mem_iwahoriCoset_iff {j : ℤ} {g : AdicGeneralLinear v n} : g ∈ piI v n j ↔ ‖g.val.det‖ = q v ^ (-j) ∧ g.val ∈ box v (HereditaryOrderPowerBound j) := Iff.rfl

theorem stab_mul {y : Fin n → ℝ} {g h : AdicGeneralLinear v n} (hg : g ∈ stab v y) (hh : h ∈ stab v y) : g * h ∈ stab v y :=
  ⟨by rw [Units.val_mul, det_mul, norm_mul, hg.1, hh.1, one_mul], box_mul (E := fun a b => y a - y b) (E' := fun a b => y a - y b) (fun _ _ _ => by simp) hg.2 hh.2⟩

theorem stab_inv {y : Fin n → ℝ} {g : AdicGeneralLinear v n} (hg : g ∈ stab v y) : g⁻¹ ∈ stab v y := by
  refine ⟨by rw [coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, hg.1, inv_one], fun a b => ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 a.pos.ne'
  rw [coe_units_inv, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hg.1, inv_one, one_mul, adjugate_apply]
  refine (det_le (u := Function.update y b (y a + n * (b.val - a.val))) (y := y) fun c d => ?_).trans (le_of_eq ?_)
  · by_cases hc : c = b
    · subst hc
      by_cases hd : d = a
      · subst hd; simp [hn]
      · simp [hd, Real.rpow_nonneg q0.le]
    · simpa [hc] using hg.2 c d
  · rw [Finset.sum_update_of_mem (Finset.mem_univ b), ← Finset.add_sum_erase _ y (Finset.mem_univ b), Finset.sdiff_singleton_eq_erase]
    congr 1; field_simp; ring

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
