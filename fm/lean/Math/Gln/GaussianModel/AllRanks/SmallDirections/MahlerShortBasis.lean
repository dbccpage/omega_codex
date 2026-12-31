import Gln.GaussianModel.AllRanks.SmallDirections.Local
import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.SuccessiveMinima

namespace Grand.Scalar

open Finset Matrix Tube
open scoped BigOperators

variable {n p : ℕ} {X : ℝ}

theorem exists_matrix [Fact p.Prime] (f : (Fin n → ℤ) →+ ZMod p) {i} (h : f (Pi.single i 1) ≠ 0) :
    ∃ b : Matrix (Fin n) (Fin n) ℤ, b.det = p ∧ ∀ t, t ∈ Set.range b.mulVec ↔ f t = 0 := by
  choose c e using fun j => ZMod.intCast_surjective (-f (Pi.single j 1) / f (Pi.single i 1))
  have off (m : Fin n → ℤ) (a j) (h : j ∈ ({i}ᶜ : Finset _)) : Function.update m i a j = m j := Function.update_of_ne (by simpa using h) ..
  have mul (m : Fin n → ℤ) : updateRow 1 i (Function.update c i p) *ᵥ m = Function.update m i (p * m i + ∑ j ∈ {i}ᶜ, c j * m j) := by
    rw [updateRow_mulVec, one_mulVec, dotProduct, Fintype.sum_eq_add_sum_compl i]; simp +contextual only [off, Function.update_self]
  have val (m : Fin n → ℤ) (a) : f (Function.update m i a) = 0 ↔ (p : ℤ) ∣ a - ∑ j ∈ {i}ᶜ, c j * m j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← div_left_inj' h, apply_eq_sum f, Fintype.sum_eq_add_sum_compl i]
    simp +contextual only [off]; simp [e, add_div, h, sum_div, neg_div, div_mul_eq_mul_div, Int.cast_comm]
  refine ⟨updateRow 1 i (Function.update c i p), by simp [← cramer_transpose_apply], fun t => ⟨fun ⟨m, e⟩ => by simp [← e, mul, val], fun z => ?_⟩⟩
  obtain ⟨a, k⟩ := (val t (t i)).1 (by simpa)
  exact ⟨Function.update t i a, by simp +contextual only [mul, off]; simp [← k]⟩

variable (n) in
theorem exists_short_basis {L : ℝ} (l : 1 ≤ L) : ∃ M : ℝ, ∀ X > (0 : ℝ), ∀ a : Matrix (Fin n) (Fin n) ℤ, |(a.det : ℝ)| ≤ X ^ n → (∀ m ≠ 0, X ≤ L * ‖a *ᵥ m‖) →
    ∃ b : Matrix (Fin n) (Fin n) ℤ, |b.det| = |a.det| ∧ Set.range b.mulVec = Set.range a.mulVec ∧ ∀ i j, |(b i j : ℝ)| ≤ M * X := by
  obtain ⟨C, c, round⟩ := exists_round n
  refine ⟨√((C * L ^ 2) ^ n), fun X x a d far => ?_⟩
  let Q (b : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := (X ^ 2)⁻¹ • ((ofInt b)ᵀ * ofInt b)
  have det (b) : (Q b).det = (b.det / X ^ n) ^ 2 := by simp [Q, show (ofInt b).det = b.det from (Int.cast_det b).symm]; ring
  have le (b : Matrix (Fin n) (Fin n) ℤ) (m i) : ((b *ᵥ m) i / X : ℝ) ^ 2 ≤ quad (Q b) (pt m) := by
    refine (single_le_sum (f := fun i => ((b *ᵥ m) i / X : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq ?_
    simp only [quad, Q, smul_mulVec, dotProduct_smul, ← mulVec_mulVec]; rw [dotProduct_mulVec, vecMul_transpose, dotProduct, smul_sum]
    exact sum_congr rfl fun i _ => by simp [mulVec, dotProduct, ofInt, pt]; ring
  have z : a.det ≠ 0 := det_ne_zero_iff.2 fun m e => by_contra fun z => x.not_ge (by simpa [e] using far m z)
  have pos {b : Matrix (Fin n) (Fin n) ℤ} (z : b.det ≠ 0) : (Q b).PosDef :=
    (((posSemidef_conjTranspose_mul_self (ofInt b)).smul (a := (X ^ 2)⁻¹) (by positivity)).posDef_iff_isUnit).2
      ((Q b).isUnit_iff_isUnit_det.2 (by rw [det]; exact Ne.isUnit (by positivity)))
  obtain ⟨γ, h⟩ := round _ (pos z)
  have low := (h (L ^ 2) (by positivity)).1 fun m z => by
    obtain ⟨i, top⟩ := have := (Function.ne_iff.1 z).nonempty; Finite.exists_max fun i => ‖(a *ᵥ m) i‖
    grw [← le a m i, ← mul_pow, one_le_sq_iff_one_le_abs, ← mul_div_assoc, abs_div, abs_mul, ← le_abs_self L, abs_of_pos x, one_le_div x, far m z,
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 top]; rfl
  have mul : ofInt (a * γ.1) = ofInt a * ofInt γ.1 := Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [show (ofInt γ.1)ᵀ * Q a * ofInt γ.1 = Q (a * γ.1) by simp only [Q, mul]; simp [mul_assoc]] at low
  have e : |(a * γ.1).det| = |a.det| := by simp [Int.isUnit_iff_abs_eq.1 (isUnits_det_units γ)]
  refine ⟨a * γ.1, e, ?_, fun i j => ?_⟩
  · rw [← (mulVec_surjective_iff_isUnit.2 γ.isUnit).range_comp a.mulVec]; simp [Function.comp_def]
  have := (le _ (Pi.single j 1) i).trans (upper_of_lower (pos (abs_ne_zero.1 (e ▸ abs_ne_zero.2 z))) (one_le_mul_of_one_le_of_one_le c (one_le_pow₀ l)) low _)
  have one : (Q (a * γ.1)).det ≤ 1 := by
    rwa [det, sq_le_one_iff_abs_le_one, abs_div, ← Int.cast_abs, e, Int.cast_abs, abs_of_pos (pow_pos x n), div_le_one (pow_pos x n)]
  grw [show pt (Pi.single j 1) ⬝ᵥ pt (Pi.single j 1) = 1 by simp [pt, dotProduct, Pi.single_apply], one, mulVec_single_one, mul_one, mul_one] at this
  simpa [abs_div, abs_of_pos x, div_le_iff₀ x] using Real.abs_le_sqrt this

theorem le_collisions (f : (Fin n → ℤ) →+ ZMod p) (x : 1 ≤ X) {u} (z : u ≠ 0) (h : f u = 0) {L : ℕ} (l : L * ‖u‖ ≤ X) :
    L / (50 * X) ^ n ≤ 𝔼 s ∈ cube n (2 * X), 𝔼 t ∈ cube n (2 * X), hit (f (t - s)) + (p : ℝ)⁻¹ := by
  have q : 0 < X := by linarith
  have ne := cube_nonempty (n := n) (Y := 2 * X) (by positivity)
  simp only [hit, expect_sub_distrib, expect_const ne, sub_add_cancel]
  simp only [expect_eq_sum_div_card, sum_boole, ← sum_div, ← Nat.cast_sum, div_div, ← sq]
  have many : ∑ _ ∈ cube n X, L ≤ ∑ s ∈ cube n (2 * X), #{t ∈ cube n (2 * X) | f (t - s) = 0} := by
    refine (sum_le_sum fun s m => ?_).trans (sum_le_sum_of_subset fun s m => (mem_cube (by positivity)).2 (by linarith [(mem_cube q.le).1 m]))
    refine le_card_of_inj_on_range (s + · • u) (fun k a => mem_filter.2 ⟨(mem_cube (by positivity)).2 ?_, by rw [add_sub_cancel_left, map_nsmul, h, smul_zero]⟩)
      fun j _ k _ e => Int.natCast_inj.1 (smul_left_injective ℤ z (by simpa only [natCast_zsmul] using add_left_cancel e))
    grw [norm_add_le, norm_nsmul_le, a, l, (mem_cube q.le).1 m, two_mul]
  have := ne.card_pos
  grw [← many, sum_const, smul_eq_mul, Nat.cast_mul, ← le_card_cube q.le, card_cube_le (by positivity), show 2 * (2 * X) + 1 ≤ 5 * X by linarith,
    ← (lt_add_one X).le, show (50 : ℝ) = 2 * 5 * 5 by norm_num]
  simp only [mul_pow, div_pow]; exact le_of_eq (by field)

end Grand.Scalar
