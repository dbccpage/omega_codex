import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped PowerSeries Topology
namespace ArtinAllFieldsProofs.ArcExistence
open Filter IsLocalRing

variable {C : Type} [NormedField C] [IsUltrametricDist C]

structure ExtWt (w : ℕ → ℝ) : Prop where
  zero : w 0 = 1
  one_le : ∀ k, 1 ≤ w k
  mul_le : ∀ a b, w a * w b ≤ w (a + b)

theorem ExtWt.pos {w : ℕ → ℝ} (h : ExtWt w) (k : ℕ) : 0 < w k := lt_of_lt_of_le one_pos (h.one_le k)

theorem exists_extWt (M : ℕ → ℝ) : ∃ w, ExtWt w ∧ ∀ k, k ≠ 0 → M k ≤ w k := by
  refine ⟨fun k => (1 + ∑ i ∈ Finset.range (k + 1), |M i|) ^ k, ⟨by simp, fun k => one_le_pow₀ ?_, fun a b => ?_⟩, fun k hk => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  · have H : ∀ {x y : ℕ}, x ≤ y → ∑ i ∈ Finset.range (x + 1), |M i| ≤ ∑ i ∈ Finset.range (y + 1), |M i| := fun {x y} l =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun i _ _ => abs_nonneg _
    have Z : ∀ x : ℕ, 0 ≤ 1 + ∑ i ∈ Finset.range (x + 1), |M i| := fun x =>
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg _)
    simp only [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (Z a) (by linarith [H (Nat.le_add_right a b)]) _) (pow_le_pow_left₀ (Z b) (by linarith [H (Nat.le_add_left b a)]) _)
      (pow_nonneg (Z b) _) (pow_nonneg (Z _) _)
  · refine le_trans ?_ (le_self_pow₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)) hk)
    have := Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.self_mem_range_succ k)
    linarith [le_abs_self (M k)]

def extBall {w : ℕ → ℝ} (hw : ExtWt w) : Subring C⟦X⟧ where
  carrier := {f | ∀ k, ‖PowerSeries.coeff k f‖ ≤ w k}
  zero_mem' k := by simp [(hw.pos k).le]
  one_mem' k := by
    rw [PowerSeries.coeff_one]
    split <;> simp [(hw.pos k).le, hw.one_le k]
  neg_mem' {f} h k := by simpa using h k
  add_mem' {f g} hf hg k := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf k) (hg k))
  mul_mem' {f g} hf hg k := by
    rw [PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hw.pos k).le fun x hx => ?_
    rw [norm_mul, ← (Finset.HasAntidiagonal.mem_antidiagonal (a := x)).1 hx]
    exact (mul_le_mul (hf _) (hg _) (norm_nonneg _) (hw.pos _).le).trans (hw.mul_le _ _)

variable {w : ℕ → ℝ} (hw : ExtWt w)

theorem mem_extBall {f : C⟦X⟧} : f ∈ extBall hw ↔ ∀ k, ‖PowerSeries.coeff k f‖ ≤ w k := Iff.rfl

theorem C_mem_extBall {a : C} (h : ‖a‖ ≤ 1) : PowerSeries.C a ∈ extBall hw := fun k => by
  rw [PowerSeries.coeff_C]
  split
  · next h0 => subst h0; exact h.trans (hw.one_le 0)
  · simp [(hw.pos k).le]

def extIdeal (a : C) (ha : ‖a‖ ≤ 1) : Ideal (extBall (C := C) hw) := Ideal.span {⟨PowerSeries.C a, C_mem_extBall hw ha⟩}

theorem mem_extIdeal_pow {a : C} (ha : ‖a‖ ≤ 1) (h0 : a ≠ 0) {x : extBall (C := C) hw} {n : ℕ} :
    x ∈ extIdeal hw a ha ^ n ↔ ∀ k, ‖PowerSeries.coeff k x.1‖ ≤ ‖a‖ ^ n * w k := by
  rw [extIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩ k
    rw [Subring.coe_mul, SubmonoidClass.coe_pow, ← map_pow, PowerSeries.coeff_C_mul, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (y.2 k) (by positivity)
  · intro h
    have hm : PowerSeries.C ((a ^ n)⁻¹) * x.1 ∈ extBall hw := fun k => by
      rw [PowerSeries.coeff_C_mul, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos (norm_pos_iff.2 h0) n)]
      exact h k
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, SubmonoidClass.coe_pow, ← map_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero n h0), map_one, one_mul]

theorem extIdeal_complete [CompleteSpace C] {a : C} (ha : ‖a‖ < 1) (h0 : a ≠ 0) :
    IsAdicComplete (extIdeal hw a ha.le) (extBall (C := C) hw) := by
  have lim : ∀ k, Tendsto (fun n => ‖a‖ ^ n * w k) atTop (𝓝 0) := fun k => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).mul_const (w k)
  refine { haus' := fun x h => ?_, prec' := fun f hf => ?_ }
  · refine Subtype.ext (PowerSeries.ext fun k => ?_)
    have : ∀ n, ‖PowerSeries.coeff k x.1‖ ≤ ‖a‖ ^ n * w k := fun n => by
      have := h n
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero] at this
      exact (mem_extIdeal_pow hw ha.le h0).1 this k
    simpa using norm_le_zero_iff.1 (ge_of_tendsto' (lim k) this)
  · have hd : ∀ k m n, m ≤ n → ‖PowerSeries.coeff k (f m).1 - PowerSeries.coeff k (f n).1‖ ≤ ‖a‖ ^ m * w k := fun k m n l => by
      have := hf l
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at this
      have := (mem_extIdeal_pow hw ha.le h0).1 this k
      rwa [AddSubgroupClass.coe_sub, map_sub] at this
    have hc : ∀ k, CauchySeq fun n => PowerSeries.coeff k (f n).1 := fun k =>
      cauchySeq_of_le_tendsto_0' _ (fun m n l => by rw [dist_eq_norm]; exact hd k m n l) (lim k)
    choose g hg using fun k => cauchySeq_tendsto_of_complete (hc k)
    have hgm : PowerSeries.mk g ∈ extBall hw := fun k => by
      rw [PowerSeries.coeff_mk]
      exact le_of_tendsto' (hg k).norm fun n => (f n).2 k
    refine ⟨⟨_, hgm⟩, fun n => ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, mem_extIdeal_pow hw ha.le h0]
    intro k
    rw [AddSubgroupClass.coe_sub, map_sub, PowerSeries.coeff_mk]
    exact le_of_tendsto ((tendsto_const_nhds.sub (hg k)).norm) (eventually_atTop.2 ⟨n, fun m l => hd k n m l⟩)

omit [IsUltrametricDist C] in
theorem exists_large_small [IsAlgClosed C] {x : C} (h0 : x ≠ 0) (h1 : ‖x‖ < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ a : C, a ≠ 0 ∧ ‖a‖ < 1 ∧ r ≤ ‖a‖ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) hr
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hna : ‖a‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ha]
  refine ⟨a, fun h => h0 ?_, lt_of_not_ge fun h => ?_, le_of_not_gt fun h => ?_⟩
  · rw [← ha, h, zero_pow n.succ_ne_zero]
  · exact absurd (hna ▸ one_le_pow₀ h : 1 ≤ ‖x‖) h1.not_ge
  · have : ‖x‖ ≤ r ^ (n + 1) := hna ▸ pow_le_pow_left₀ (norm_nonneg a) h.le _
    linarith [pow_le_pow_of_le_one hr0 hr.le (show n ≤ n + 1 by omega)]

end ArtinAllFieldsProofs.ArcExistence
