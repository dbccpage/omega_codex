import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset Real
open Matrix.SpecialLinearGroup (transvection transvection_add transvection_coe)
open scoped MatrixGroups Pointwise

namespace Modular

section Group

variable {G : Type*} [Group G] {A : Set G} {D : ℕ}

theorem pow_eq_univ_of_conj_mem {B : Set G} (hA : A ^ D = Set.univ) (g : G)
    (mem : ∀ γ ∈ A, g⁻¹ * γ * g ∈ B) : B ^ D = Set.univ := by
  have subset : MulAut.conj g⁻¹ '' A ⊆ B := by simpa [Set.subset_def] using mem
  grw [← Set.univ_subset_iff, ← subset, ← Set.image_pow, hA,
    Set.image_univ_of_surjective (MulEquiv.surjective _)]

variable [Fintype G] (hD : 0 < D)
include hD

theorem spectral_gap (hA : A ^ D = Set.univ) {x : G → ℝ} (hx : ∑ h, x h = 0) :
    ∃ γ ∈ A, ∑ h, (x h + x (γ⁻¹ * h)) ^ 2 / 4 ≤ exp (-1 / (2 * D) ^ 2) * ∑ h, x h ^ 2 := by
  let U (g : G) : EuclideanSpace ℝ G := .toLp 2 fun h ↦ x (g⁻¹ * h)
  have dist_mul (g a b) : dist (U (g * a)) (U (g * b)) = dist (U a) (U b) := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, ← Equiv.sum_comp (.mulLeft g)]
    simp [U, mul_assoc]
  obtain ⟨γ, hγ, largest⟩ := A.exists_max_image (fun γ ↦ dist (U 1) (U γ)) A.toFinite <|
    A.nonempty_iff_ne_empty.2 fun empty ↦ by simp [empty, hD.ne', Set.empty_ne_univ] at hA
  have short (n : ℕ) : ∀ g ∈ A ^ n, dist (U 1) (U g) ≤ n * dist (U 1) (U γ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro _ ⟨g, hg, a, ha, rfl⟩
      grw [dist_triangle _ (U (g * 1)), dist_mul, mul_one, ih g hg, largest a ha, Nat.cast_succ,
        add_one_mul]
  have sum_U : ∑ g, U g = 0 := by
    ext h
    simpa [U, hx] using Equiv.sum_comp ((Equiv.inv _).trans (.mulRight h)) x
  have moved : ‖U 1‖ / D ≤ ‖U 1 - U γ‖ := by
    rw [div_le_iff₀' (by positivity)]
    simpa [sum_U, dist_eq_norm, RCLike.norm_nsmul ℝ, Fintype.card_pos] using
      dist_sum_sum_le_of_le univ fun g _ ↦ short D g (by simp [hA])
  have norm_U (g) : ‖U g‖ ^ 2 = ∑ h, x h ^ 2 := by
    simpa [U, EuclideanSpace.real_norm_sq_eq] using Equiv.sum_comp (.mulLeft g⁻¹) (x · ^ 2)
  refine ⟨γ, hγ, ?_⟩
  calc _ = ‖U 1 + U γ‖ ^ 2 / 4 := by simp [U, EuclideanSpace.real_norm_sq_eq, sum_div]
    _ = ‖U 1‖ ^ 2 - ‖U 1 - U γ‖ ^ 2 / 4 := by
        linarith [parallelogram_law_with_norm ℝ (U 1) (U γ), norm_U 1, norm_U γ]
    _ ≤ _ := by
        grw [← moved, ← norm_U 1, ← add_one_le_exp]
        exact le_of_eq (by field)

omit hD in
theorem pow_mul_pow_le_prod {ι Γ : Type*} [Fintype ι] [LinearOrderedCommGroupWithZero Γ] {ν : ι → Γ}
    {δ M : Γ} (hM : 0 < M) (le_M : ∀ i, ν i ≤ M) {e : ι → ℕ} {k m : ℕ} [NeZero k]
    (sum_eq : ∑ i, e i = k)
    (spread : ∀ i, k ≤ e i * m) (large : (δ * M) ^ k ≤ ∏ i, ν i ^ e i) :
    δ ^ m * M ^ Fintype.card ι ≤ ∏ i, ν i := by
  rw [← le_div_iff₀ (pow_pos hM _), ← pow_le_pow_iff_left₀ zero_le zero_le (NeZero.ne k)]
  rw [mul_pow, ← le_div_iff₀ (pow_pos hM _)] at large
  calc _ ≤ (∏ i, (ν i / M) ^ e i) ^ m := by
        grw [pow_right_comm, large]
        simp [div_pow, prod_pow_eq_pow_sum, sum_eq]
    _ ≤ ∏ i, (ν i / M) ^ k := by
        simp only [← prod_pow, ← pow_mul]
        exact prod_le_prod' fun i _ ↦
          pow_le_pow_right_of_le_one' (div_le_one_of_le₀ (le_M i) zero_le) (spread i)
    _ = _ := by simp [prod_pow]

theorem exists_pow_le_prod_of_pow_eq_univ {Ω Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {ν : Ω → G → Γ} {w₀ g₀} (largest : ∀ w g, ν w g ≤ ν w₀ g₀) {ε : Γ}
    (step : ∀ e : G → ℕ, 0 < ∑ h, e h → ∀ w,
      {γ | ∃ w', ε ^ (∑ h, e h) * ∏ h, ν w h ^ e h ≤
        min (∏ h, ν w' h ^ e h) (∏ h, ν w' (γ * h) ^ e h)} ^ D = Set.univ)
    {r : ℕ} (hr : 2 * (2 * D) ^ 2 * log (2 * Fintype.card G) ≤ r) :
    ∃ w, ∀ w' g', (ε ^ (2 * r) * ν w' g') ^ Fintype.card G ≤ ∏ g, ν w g := by
  classical
  set n := Fintype.card G
  obtain ⟨e, w, sum_eq, large, close⟩ : ∃ (e : G → ℕ) (w : Ω), ∑ h, e h = 2 ^ r ∧
      (ε ^ r * ν w₀ g₀) ^ 2 ^ r ≤ ∏ h, ν w h ^ e h ∧
      ∑ h, (e h / 2 ^ r - 1 / n : ℝ) ^ 2 ≤ exp (-1 / (2 * D) ^ 2) ^ r := by
    clear hr
    induction r with
    | zero =>
      refine ⟨Pi.single g₀ 1, w₀, by simp, by simp [Pi.single_apply], ?_⟩
      simp [sub_sq, sum_add_distrib, Pi.single_apply, n, field]
      linarith
    | succ r ih =>
      obtain ⟨e, w, sum_eq, large, close⟩ := ih
      let x (h) : ℝ := e h / 2 ^ r - 1 / n
      obtain ⟨γ, ⟨w', le⟩, gap⟩ := spectral_gap hD (step e (by simp [sum_eq]) w) (x := x) <| by
        simp [x, ← sum_div, ← Nat.cast_sum, sum_eq, n]
      refine ⟨fun h ↦ e h + e (γ⁻¹ * h), w', ?_, ?_, ?_⟩
      · rw [sum_add_distrib, (Group.mulLeft_bijective _).sum_comp, sum_eq, pow_succ, mul_two]
      · calc _ = (ε ^ 2 ^ r * (ε ^ r * ν w₀ g₀) ^ 2 ^ r) ^ 2 := by
              rw [← mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ', ← pow_succ]
          _ ≤ (∏ h, ν w' h ^ e h) * ∏ h, ν w' (γ * h) ^ e h := by
              grw [large, ← sum_eq, le, sq, mul_le_mul' (min_le_left _ _) (min_le_right _ _)]
          _ = _ := by
              simp [pow_add, prod_mul_distrib,
                ← Equiv.prod_comp (.mulLeft γ) fun h ↦ ν w' h ^ e (γ⁻¹ * h)]
      · calc _ = ∑ h, (x h + x (γ⁻¹ * h)) ^ 2 / 4 := sum_congr rfl fun h _ ↦ by simp [x]; ring
          _ ≤ _ := by grw [gap, close, ← pow_succ']
  have n_pos : (0 : ℝ) < n := by positivity
  have mixed : exp (-1 / (2 * D) ^ 2) ^ r ≤ (1 / n / 2 : ℝ) ^ 2 :=
    calc _ ≤ exp (-log (2 * n)) ^ 2 := by
          rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp, mul_div_assoc', div_le_iff₀ (by positivity)]
          push_cast
          linarith
      _ = _ := by rw [exp_neg, exp_log (by positivity), div_div, one_div, mul_comm]
  have spread (h) : 2 ^ r ≤ e h * (n * 2) := by
    grw [mixed, ← single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ h)] at close
    have half_le : (1 / n / 2 : ℝ) ≤ e h / 2 ^ r := by
      linarith [(abs_le_of_sq_le_sq' close (by positivity)).1]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at half_le
    exact_mod_cast half_le
  refine ⟨w, fun w' g' ↦ ?_⟩
  grw [largest w' g']
  obtain zero | pos := eq_zero_or_pos (ν w₀ g₀)
  · simp [zero, n]
  · simpa only [mul_pow, pow_mul'] using pow_mul_pow_le_prod pos (largest w) sum_eq spread large

end Group

variable {p : ℕ} [Fact p.Prime] {A : Set SL(2, ZMod p)}

abbrev shift (t : ZMod p) : SL(2, ZMod p) := transvection zero_ne_one t

variable {d : SL(2, ZMod p)} (hd : d ∈ A) (lower : d 1 0 ≠ 0)
include hd lower

theorem pow_six_eq_univ_of_shift_mem (mem : ∀ t, shift t ∈ A) : A ^ 6 = Set.univ := by
  have det_eq (g : SL(2, ZMod p)) := (Matrix.det_fin_two g.1).symm.trans g.det_coe
  have generic (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) : g ∈ A ^ 5 := by
    obtain ⟨h, h_mem, entry⟩ : ∃ h ∈ A * A * A, h 1 0 = g 1 0 := by
      let t := (g 1 0 / d 1 0 - d 0 0 - d 1 1) / d 1 0
      refine ⟨d * shift t * d, Set.mul_mem_mul (Set.mul_mem_mul hd (mem t)) hd, ?_⟩
      simp [transvection_coe, Matrix.mul_apply, t]
      field
    have factor : g = shift ((g 0 0 - h 0 0) / g 1 0) * h * shift ((g 1 1 - h 1 1) / g 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transvection_coe, Matrix.mul_apply] <;>
        grind [det_eq g, det_eq h]
    rw [factor, pow_succ, pow_succ', pow_three']
    exact Set.mul_mem_mul (Set.mul_mem_mul (mem _) h_mem) (mem _)
  refine Set.eq_univ_of_forall fun g ↦ ?_
  by_cases hg : g 1 0 = 0
  · have turned : g * d⁻¹ ∈ A ^ 5 := generic _ <| by
      simpa [Matrix.mul_apply, Matrix.adjugate_fin_two, hg, lower] using by grind [det_eq g]
    exact ⟨_, turned, d, hd, inv_mul_cancel_right g d⟩
  · exact ⟨g, generic g hg, shift 0, mem 0, by simp⟩

theorem pow_sixty_eq_univ_of_triangular (one_mem : 1 ∈ A) (inv_mem : ∀ b ∈ A, b⁻¹ ∈ A)
    (shift_mem : shift 1 ∈ A) {B : Finset (ZMod p)} (few : 2 * #B + 1 < p)
    (triangular : ∀ x ≠ 0, x ∉ B → ∃ b ∈ A, b 1 0 = 0 ∧ b 1 1 = x) : A ^ 60 = Set.univ := by
  have conj {b t} {n : ℕ} (hb : b ∈ A) (zero : b 1 0 = 0) (ht : shift t ∈ A ^ n) :
      shift (b 1 1 ^ 2 * t) ∈ A ^ (n + 2) := by
    have conj_eq : shift (b 1 1 ^ 2 * t) = b⁻¹ * shift t * b := by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transvection_coe, Matrix.mul_apply, zero]
      grind [(Matrix.det_fin_two b.1).symm.trans b.det_coe]
    rw [conj_eq, pow_succ, pow_succ']
    exact Set.mul_mem_mul (Set.mul_mem_mul (inv_mem b hb) ht) hb
  have square (s : ZMod p) : shift (s ^ 2) ∈ A ^ 5 := by
    obtain rfl | hs := eq_or_ne s 0
    · simpa using Set.one_mem_pow one_mem
    obtain ⟨x, -, hx⟩ :=
      exists_mem_notMem_of_card_lt_card (s := insert 0 (B ∪ B.image (s / ·))) (t := univ) <| by
      grw [card_insert_le, card_union_le, card_image_le, ← two_mul, few, card_univ, ZMod.card]
    obtain ⟨b, hb, zero, entry⟩ := triangular x (by grind) (by grind)
    obtain ⟨b', hb', zero', entry'⟩ := triangular (s / x) (by grind) (by grind)
    rw [show s ^ 2 = b 1 1 ^ 2 * (b' 1 1 ^ 2 * 1) by grind]
    exact conj hb zero (conj hb' zero' (by simpa))
  have short (t : ZMod p) : shift t ∈ A ^ 10 := by
    obtain ⟨s, s', rfl⟩ := t.sq_add_sq
    rw [shift, transvection_add, pow_add A 5 5]
    exact Set.mul_mem_mul (square s) (square s')
  rw [pow_mul A 10 6]
  exact pow_six_eq_univ_of_shift_mem (Set.subset_pow one_mem (by simp) hd) lower short

omit hd lower

theorem log_two_mul_card_le : log (2 * Fintype.card SL(2, ZMod p)) ≤ 5 * log p := by
  have p_pos := NeZero.pos p
  have card_le : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    simpa using (Nat.card_le_card_of_injective (fun g : SL(2, ZMod p) ↦ g.1)
      Subtype.val_injective).trans_eq (show Nat.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 by simp [← pow_mul])
  grw [card_le, Nat.ofNat_le_cast.2 (Fact.out : p.Prime).two_le, Nat.cast_pow, ← pow_succ',
    log_pow]
  norm_num

end Modular
