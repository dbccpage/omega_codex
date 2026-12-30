import Gln.GaussianModel.AllRanks.Chart.Cuts
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.GroupAction
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.PositiveVolume
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.VanishingRelations

namespace Grand.Label

open Matrix Set Tube Limit Filter Topology Function
open scoped ComplexOrder

abbrev Square (n : ℕ) := Fin n → Fin n → ℝ

variable {n M : ℕ} [NeZero M] {P 𝕜 ι : Type} [RCLike 𝕜] {N : Window} (U : Chart n N) {y : Square n}

theorem continuous_sharp : Continuous fun y : Square n => Coord.mk (of y) 0 0 :=
  (Chart.sharpLinear ∘ₗ (ofLinearEquiv ℝ).toLinearMap).continuous_of_finiteDimensional

def lattices : Set (Square n) := {y | .mk (of y) 0 0 ∈ U.box}

theorem isCompact_lattices : IsCompact (lattices U) :=
  (U.box.isCompact.image (f := fun x => of.symm x.g) Coord.continuous_g).of_isClosed_subset (U.box.isCompact.isClosed.preimage continuous_sharp)
    fun y h => ⟨_, h, by simp⟩

variable {U}

theorem mem_lattices (h : U.box.ω (.mk (of y) 0 0) ≠ 0) : y ∈ lattices U := Box.mem_of_ne _ (valid_mk _) h

variable [HasField n] [Setting n P]

theorem degree_add {D D' : P → 𝕜} (t : Tame D) (t' : Tame D') : degree U (fun p => D p + D' p) = degree U D + degree U D' := by
  simp only [degree, cls_add t t', mul_add, add_mul, map_add]

theorem degree_sum {s : Finset ι} {D : ι → P → 𝕜} (t : ∀ i ∈ s, Tame (D i)) : degree U (fun p => ∑ i ∈ s, D i p) = ∑ i ∈ s, degree U (D i) := by
  simp only [degree, cls_sum t, Finset.mul_sum, Finset.sum_mul, map_sum]

theorem degree_mul (c : ℂ) (D : P → ℂ) : degree U (fun p => c * D p) = c * degree U D := by simp [degree, cls_const_mul]

theorem degree_ofReal (D : P → ℝ) : degree U (fun p => (D p : ℂ)) = degree U D := by rw [degree, cls_ofReal, degree]

theorem degree_congr {D D' : P → 𝕜} (t : Tame D) (t' : Tame D') (e : ∀ p, z p = 0 → D p = D' p) : degree U D = degree U D' := by
  rw [degree, livesOn_z.congr t t' e, degree]

theorem degree_eq_zero {D : P → 𝕜} (e : ∀ p, z p = 0 → D p = 0) : degree U D = 0 := by rw [degree, livesOn_z.mul_eq_zero e, zero_mul, map_zero]

theorem inside_of_supports {D : P → ℝ} (h : U.Supports D) : Inside U (placesNotOverInfinity P U) {p | z p = 0} D := ⟨h, fun _ s ne => Chart.isSharp_of_ne h ne s⟩

variable (P U) in
theorem pow_mem_positive : (cls (first P U) * cls fun p => -last P U p) ^ (frank n - 1) ∈ positive U (placesNotOverInfinity P U) {p | z p = 0} :=
  pow_mem (mul_mem ((nefOn_first P U).mem_positive subset_rfl livesOn_z) ((NefOn.of_convex (convex_last P U)).mem_positive subset_rfl livesOn_z)) _

theorem degree_nonneg {D : P → ℝ} (h : U.Supports D) (l : 0 ≤ D) : 0 ≤ (-1) ^ (frank n - 1) * degree U D := by
  have := (inside_of_supports h).num_nonneg l (pow_mem_positive P U)
  obtain e | e := (frank n - 1).even_or_odd <;> simpa only [degree, cls_neg, mul_neg, e.neg_pow, map_neg, one_pow, one_mul, neg_mul] using this

theorem norm_degree_le_mul {D B : P → ℝ} {ε : ℝ} (h : U.Supports D) (h' : U.Supports B) (l : ∀ p ∈ placesNotOverInfinity P U, |D p| ≤ ε * B p) :
    ‖degree U D‖ ≤ |ε| * ‖degree U B‖ := by
  have := (inside_of_supports h).norm_num_le (inside_of_supports h') livesOn_z (pow_mem_positive P U) l
  obtain e | e := (frank n - 1).even_or_odd <;> simpa only [degree, cls_neg, mul_neg, e.neg_pow, map_neg, norm_neg] using this

theorem norm_degree_le {D : P → ℂ} {ε : ℝ} (h : U.Supports D) (l : ∀ p ∈ placesNotOverInfinity P U, ‖D p‖ ≤ ε * U.time (chain p)) :
    ‖degree U D‖ ≤ 2 * (|ε| * ‖degree U fun p : P => U.time (chain p)‖) := by
  rw [degree, h.tame.cls_parts, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_add, map_smul, two_mul]
  refine norm_add_le_of_le (norm_degree_le_mul h.re (U.supports_time P) fun p s => (Complex.abs_re_le_norm _).trans (l p s)) ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  exact norm_degree_le_mul h.im (U.supports_time P) fun p s => (Complex.abs_im_le_norm _).trans (l p s)

variable (P) in
theorem bounded_degree {R : ι → ℝ} {U : ι → Chart n N} (h : Chart.IsBounded R U) : Bounded R fun i => degree (U i) fun p : P => (U i).time (chain p) := by
  have cut {k : ι → ℤ} (A : ∀ i, (U i).Adapted (k i)) :
      ∃ x : ι → P → ℝ, BoundedTame R x ∧ ∀ i p, (U i).IsSharp (chain p) → x i p = (U i).cutTime (k i) (chain p) :=
    ⟨_, (basic_basicCut (a := fun _ => 0) h.size h.height (h.adapted A) (.const _)).bounded_total P, fun i p s =>
      (total_congr ((basicCut_origin (chain p).dim_ne_zero ..).trans (exactCut_origin (chain p).dim_ne_zero ..).symm)
        fun _ => ((A i).inReach le_rfl).basicCut_eq (Chart.mem_reach s.mem le_rfl)).trans (s.total_exactCut (A i))⟩
  obtain ⟨x, tx, ex⟩ := cut (k := fun i => (U i).index - 1) fun i => (U i).adapted (by omega) (by omega)
  obtain ⟨y, ty, ey⟩ := cut (k := fun i => (U i).index + 2) fun i => (U i).adapted (by omega) (by omega)
  refine (((Bounded.const (cls (z : P → ℝ))).mul (h.tame_time P).cls).mul ((tx.cls.mul ty.cls).pow (frank n - 1))).num.congr fun i => congrArg num ?_
  by_cases cl : (U i).datum.Clean
  swap; · simp only [Chart.z_mul_of_unclean ((U i).supports_time P) cl, zero_mul]
  have lives := (livesOn_z.mul_cls fun p : P => (U i).time (chain p)).mono (Z' := placesNotOverInfinity P (U i)) fun p m => ⟨(U i).mem_patch m.2, m.1⟩
  have a := lives.congr (tx.tame i) (tame_first P (U i)) fun p s => by rw [ex i p s, first_eq cl p s, Chart.IsSharp.cutTime_eq_enter s (by omega)]
  have b := lives.congr (ty.tame i) (tame_last P (U i)) fun p s => by rw [ey i p s, last_eq p s, Chart.IsSharp.cutTime_eq_leave s le_rfl]
  exact mul_pow_congr (by linear_combination cls (y i) * a + cls (first P (U i)) * b) _

theorem IsExceptional.degree_ne_zero {U : Chart n (.sym M)} {p₀ : P} (h : IsExceptional p₀) (d : fieldLevel n ∣ M) (cl : U.datum.Clean) (s : U.IsSharp (chain p₀))
    (pos : 0 < U.box.ω (U.point (chain p₀))) {V} (hV : V ∈ 𝓝 (U.point (chain p₀))) {D : P → ℝ} {C : ℝ} (hD : U.Supports D) (h0 : ∀ p, 0 ≤ C * D p)
    (l : ∀ p ∈ placesNotOverInfinity P U, U.point (chain p) ∈ V → U.time (chain p) ≤ C * D p) : degree U D ≠ 0 := fun zero => by
  obtain ⟨x, ψ, sub, ne⟩ := h.exists_num_ne_zero cl s pos hV
  have s := supports_labelled (P := P) (U := U) ψ.contDiff
  rw [sub_pow, Finset.mul_sum, map_sum] at ne
  refine ne (Finset.sum_eq_zero fun i _ => ?_)
  suffices num (cls (z : P → ℝ) * cls (labelled P U ψ) * cls (first P U) ^ i * cls (last P U) ^ (2 * frank n - 2 - i)) = 0 by
    rw [← smul_zero ((-1) ^ (i + (2 * frank n - 2)) * (2 * frank n - 2).choose i : ℤ), ← this, ← map_zsmul, zsmul_eq_mul]; congr 1; push_cast; ring
  obtain l | rfl | l := lt_trichotomy i (frank n - 1)
  · rw [mul_right_comm, ← pow_mul_pow_sub (cls (last P U)) (by omega : frank n ≤ _), ← mul_assoc, leave_pow d cl s (tame_last P U) last_eq]; simp
  · rw [show 2 * frank n - 2 - (frank n - 1) = frank n - 1 by omega, mul_assoc, ← mul_pow]
    refine norm_le_zero_iff.1 ((norm_degree_le_mul (ε := C) s hD fun p hp => ?_).trans (by simp [zero]))
    by_cases e : ψ (U.point (chain p)) = 0
    · simpa [labelled, e] using h0 p
    · exact (abs_of_nonneg (mul_nonneg ψ.nonneg (U.time_nonneg _))).trans_le ((mul_le_of_le_one_left (U.time_nonneg _) ψ.le_one).trans (l p hp (sub e)))
  · rw [← pow_mul_pow_sub (cls (first P U)) (by omega : frank n ≤ i), ← mul_assoc, enter_pow d cl s (tame_first P U) (first_eq cl)]; simp

variable (P U) in
def HasDegree (f : Square n → ℂ) (s : ℂ) : Prop :=
  ∃ D : P → ℂ, U.Supports D ∧ (∀ p, U.IsSharp (chain p) → D p = f (of.symm (U.g (chain p))) * U.time (chain p)) ∧ degree U D = s

variable (P U) in
theorem supports_zero : U.Supports fun _ : P => (0 : ℂ) := ⟨.zero, 0, by simp⟩

namespace HasDegree

variable {f f' : Square n → ℂ} {s s' : ℂ}

protected theorem zero : HasDegree P U (fun _ => 0) 0 := ⟨_, supports_zero P U, by simp, degree_eq_zero fun _ _ => rfl⟩

protected theorem add (h : HasDegree P U f s) (h' : HasDegree P U f' s') : HasDegree P U (fun y => f y + f' y) (s + s') := by
  obtain ⟨⟨D, a, e, rfl⟩, D', a', e', rfl⟩ := And.intro h h'
  exact ⟨_, a.add a', fun p m => by rw [e p m, e' p m, add_mul], degree_add a.tame a'.tame⟩

theorem const_mul (h : HasDegree P U f s) (c : ℂ) : HasDegree P U (fun y => c * f y) (c * s) := by
  obtain ⟨D, a, e, rfl⟩ := h
  exact ⟨_, a.mul c, fun p m => by rw [e p m, mul_assoc], degree_mul c D⟩

protected theorem congr (h : HasDegree P U f s) (e : ∀ p : P, U.IsSharp (chain p) → f (of.symm (U.g (chain p))) = f' (of.symm (U.g (chain p)))) :
    HasDegree P U f' s := h.imp fun _ h => ⟨h.1, fun p m => e p m ▸ h.2.1 p m, h.2.2⟩

protected theorem sum {t : Finset ι} {f : ι → Square n → ℂ} {s : ι → ℂ} (h : ∀ i ∈ t, HasDegree P U (f i) (s i)) :
    HasDegree P U (fun y => ∑ i ∈ t, f i y) (∑ i ∈ t, s i) := by
  induction t using Finset.cons_induction with
  | empty => exact .zero
  | cons i t _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem unique (h : HasDegree P U f s) (h' : HasDegree P U f s') : s = s' := by
  obtain ⟨⟨D, a, e, rfl⟩, D', a', e', rfl⟩ := And.intro h h'
  exact degree_congr a.tame a'.tame fun p o => by_contra fun ne =>
    have m := Chart.isSharp_of_ne (a.sub a') (sub_ne_zero.2 ne) o; ne ((e p m).trans (e' p m).symm)

end Grand.Label.HasDegree
