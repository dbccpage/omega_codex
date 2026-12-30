import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.BoundedRadius
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.UnitDeterminant
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {si : K ≃+* K} {π : K}

private theorem nonneg (hs : ∀ x, ‖si x‖ = ‖x‖) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {D h : ℕ}
    {U V : Matrix (Fin D) (Fin D) K} {s : Fin D → ℤ} (uv : U * V = 1)
    (hU : ∀ i j, ‖U i j‖ ≤ 1 ∧ ‖V i j‖ ≤ 1 ∧ (s i ≠ s j → U i j = 0))
    {Q1 : Matrix (Fin h) (Fin D) K} {R1 : Matrix (Fin D) (Fin h) K} (e11 : R1 * Q1 = 1)
    {F : Matrix (Fin h) (Fin h) K} (hF : ∀ i j, ‖F i j‖ ≤ 1) {ε C : ℝ} (e0 : 0 ≤ ε) (C0 : 0 ≤ C) (eC : ε * C < 1)
    (hQ : ∀ i j, ‖Q1 i j‖ ≤ C)
    (hE : ∀ i j, ‖(R1 * F - diagonal (fun i => π ^ s i) * U * R1.map si) i j‖ ≤ ε) (i : Fin D) : 0 ≤ s i := by
  have hp := norm_pos_iff.2 h0
  have vu := mul_eq_one_comm.1 uv
  set d := diagonal fun i => π ^ s i with hd
  have c1 : d * U = U * d := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases h : s i = s j
    · rw [h, mul_comm]
    · simp [(hU i j).2.2 h]
  have c2 : V * d = d * V := by
    rw [← Matrix.mul_one (V * d), ← uv, Matrix.mul_assoc, ← Matrix.mul_assoc d, c1, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, vu, Matrix.one_mul]
  have bl : ∀ i j, V i j ≠ 0 → s j = s i := fun i j h => by
    have := congrFun (congrFun c2 i) j
    rw [diagonal_mul, mul_diagonal, mul_comm] at this
    have := congrArg norm (mul_right_cancel₀ h this)
    rw [norm_zpow, norm_zpow] at this
    exact zpow_right_injective₀ hp h1.ne this
  set E := R1 * F - d * U * R1.map si with hE'
  have e : d * R1.map si = V * (R1 * F - E) := by
    rw [hE', sub_sub_cancel, c1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, vu, Matrix.one_mul]
  let z : {i // s i < 0} × Fin h → K := fun p => R1 p.1 p.2
  have zb : ∀ i, s i < 0 → ∀ w, ‖R1 i w‖ ≤ ‖z‖ := fun i hi w => norm_le_pi_norm z (⟨i, hi⟩, w)
  have z1 : ‖z‖ ≤ ‖π‖ * max ‖z‖ ε := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨⟨i, hi⟩, w⟩ => by
    have a : ‖(V * (R1 * F - E)) i w‖ ≤ max ‖z‖ ε := by
      rw [Matrix.mul_apply]
      refine ultrametric_norm_sum_le₇ _ _ (by positivity) fun j => ?_
      by_cases hv : V i j = 0
      · simp [hv]
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hU i j).2.1).trans
        (ultrametric_norm_sub_le₆ (le_max_of_le_left ?_) (le_max_of_le_right (hE j w)))
      exact (ultrametric_norm_matrix_mul_apply_le _ _ (norm_nonneg z) zero_le_one j w (zb j (bl i j hv ▸ hi)) fun k => hF k w).trans_eq
        (mul_one _)
    rw [← e, diagonal_mul, norm_mul, Matrix.map_apply, hs, norm_zpow] at a
    have b : ‖π‖ ^ (-1 : ℤ) ≤ ‖π‖ ^ s i := zpow_le_zpow_right_of_le_one₀ hp h1.le (by omega)
    rw [← inv_mul_le_iff₀ hp, ← _root_.zpow_neg_one]
    exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans a
  have z2 : ‖z‖ ≤ ε := by
    by_contra h
    rw [max_eq_left (not_le.1 h).le] at z1
    nlinarith [not_le.1 h]
  by_contra hi
  have := ultrametric_norm_matrix_mul_apply_le R1 Q1 e0 C0 i i (fun k => (zb i (not_le.1 hi) k).trans z2) fun k => hQ k i
  rw [e11, Matrix.one_apply_eq, norm_one] at this
  linarith

def hasDiagonalSlopeShape (π : K) (β : ℕ) {μ : Type} [Fintype μ] [DecidableEq μ] (N : Matrix μ μ K) : Prop :=
  ∃ (sl : μ → ℕ) (W0 W1 V0 : Matrix μ μ K), N = diagonal (fun i => π ^ sl i) * (W0 + π • W1) ∧
    (∀ i j, ‖W0 i j‖ ≤ 1 ∧ ‖W1 i j‖ ≤ 1 ∧ ‖V0 i j‖ ≤ 1 ∧ (sl i ≠ sl j → W0 i j = 0) ∧
      (sl i ≤ β → (W0 * V0) i j = (1 : Matrix μ μ K) i j)) ∧ ∀ i, sl i ≤ β + 1

theorem block_shape_of_approx_diagonal (hs : ∀ x, ‖si x‖ = ‖x‖) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {D h n : ℕ} (β : ℕ)
    {U V : Matrix (Fin D) (Fin D) K} {s : Fin D → ℤ} (uv : U * V = 1)
    (hU : ∀ i j, ‖U i j‖ ≤ 1 ∧ ‖V i j‖ ≤ 1 ∧ (s i ≠ s j → U i j = 0))
    {Q1 : Matrix (Fin h) (Fin D) K} {R1 : Matrix (Fin D) (Fin h) K} {Q2 : Matrix (Fin h) (Fin n) K}
    {R2 : Matrix (Fin n) (Fin h) K} (e11 : R1 * Q1 = 1) (e12 : R1 * Q2 = 0)
    {F : Matrix (Fin h) (Fin h) K} (hF : ∀ i j, ‖F i j‖ ≤ 1) {ε C τ : ℝ} (e0 : 0 ≤ ε) (τ0 : 0 ≤ τ) (τC : τ ≤ C)
    (eC : ε * C ≤ ‖π‖ ^ (β + 2)) (Cτ : C * 1 * τ ≤ ‖π‖ ^ (β + 2))
    (hQ : ∀ i j, ‖Q1 i j‖ ≤ τ) (hQ2 : ∀ i j, ‖Q2 i j‖ ≤ C) (hR2 : ∀ i j, ‖R2 i j‖ ≤ C)
    (hE : ∀ i j, ‖(R1 * F - diagonal (fun i => π ^ s i) * U * R1.map si) i j‖ ≤ ε)
    (hZ : ∀ i j, ‖(R2 * F * Q2.map si) i j‖ ≤ ‖π‖ ^ (β + 1)) :
    hasDiagonalSlopeShape π β (fromRows R1 R2 * F * (fromCols Q1 Q2).map si) := by
  have hp := norm_pos_iff.2 h0
  have C0 := τ0.trans τC
  have nn := nonneg hs h0 h1 uv hU e11 hF e0 C0 (eC.trans_lt (pow_lt_one₀ hp.le h1 (by omega)))
    (fun i j => (hQ i j).trans τC) hE
  lift s to Fin D → ℕ using nn
  simp only [zpow_natCast, ne_eq, Nat.cast_inj] at hE hU
  set E := R1 * F - diagonal (fun i => π ^ s i) * U * R1.map si with hE'
  let sl : Fin D ⊕ Fin n → ℕ := Sum.elim (fun i => min (s i) (β + 1)) fun _ => β + 1
  have sb : ∀ i, sl i ≤ β + 1 := by rintro (i | i) <;> simp [sl]
  let N1 := fromBlocks (E * Q1.map si) (E * Q2.map si) (R2 * F * Q1.map si) (0 : Matrix (Fin n) (Fin n) K)
  have n1 : ∀ i j, ‖N1 i j‖ ≤ ‖π‖ ^ (β + 2) := by
    rintro (i | i) (j | j)
    · exact (ultrametric_norm_matrix_mul_apply_le _ _ e0 C0 i j (hE i) fun k => (hs _).trans_le ((hQ k j).trans τC)).trans eC
    · exact (ultrametric_norm_matrix_mul_apply_le _ _ e0 C0 i j (hE i) fun k => (hs _).trans_le (hQ2 k j)).trans eC
    · exact (ultrametric_norm_matrix_mul_apply_le _ _ (by positivity) τ0 i j (fun k => ultrametric_norm_matrix_mul_apply_le _ _ C0 zero_le_one i k (hR2 i)
        fun l => hF l k) fun k => (hs _).trans_le (hQ k j)).trans Cτ
    · simp [N1]
  have eN : fromRows R1 R2 * F * (fromCols Q1 Q2).map si =
      fromBlocks (diagonal (fun i => π ^ s i) * U) 0 0 (R2 * F * Q2.map si) + N1 := by
    rw [fromCols_map, fromRows_mul, fromRows_mul_fromCols, fromBlocks_add, hE', Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc _ (R1.map si), Matrix.mul_assoc _ (R1.map si), ← matrix_map_mul_si, ← matrix_map_mul_si, e11, e12]
    simp
  refine ⟨sl, fromBlocks (diagonal (fun i => π ^ (s i - (β + 1))) * U) 0 0 ((π ^ (β + 1))⁻¹ • (R2 * F * Q2.map si)),
    Matrix.of fun i j => (π ^ (sl i + 1))⁻¹ * N1 i j, fromBlocks V 0 0 0, ?_, fun i j => ⟨?_, ?_, ?_, ?_, ?_⟩, sb⟩
  · rw [eN, Matrix.mul_add]
    congr 1 <;> ext i j <;> rw [diagonal_mul]
    · rcases i with i | i <;> rcases j with j | j <;> simp [sl, h0]
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    · simp; field_simp; ring
  · rcases i with i | i <;> rcases j with j | j <;> simp
    · exact mul_le_one₀ (pow_le_one₀ hp.le h1.le) (norm_nonneg _) (hU i j).1
    · rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hZ i j
  · rw [Matrix.of_apply, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (n1 i j).trans (pow_le_pow_of_le_one hp.le h1.le (by have := sb i; omega))
  · rcases i with i | i <;> rcases j with j | j <;> simp [hU]
  · rcases i with i | i <;> rcases j with j | j <;> intro h
    · simp [(hU i j).2.2 fun e => h (by simp [sl, e])]
    · rfl
    · rfl
    · exact (h rfl).elim
  · rcases i with i | i <;> intro h
    · have : s i - (β + 1) = 0 := by simp [sl] at h; omega
      rcases j with j | j <;> simp [fromBlocks_multiply, Matrix.mul_assoc, uv, Matrix.one_apply, diagonal_apply, this]
    · simp [sl] at h

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
