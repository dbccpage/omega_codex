import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LogDeterminantRemainder

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem log_det_ge (d : ℕ) : ∃ C : ℝ, ∀ T : Mat ℝ d, Tᵀ = T → nm T ≤ 1 / 2 →
    0 < (1 + T).det ∧ T.trace - (T * T).trace / 2 - C * nm T ^ 3 ≤ Real.log (1 + T).det := by
  refine ⟨2 * d, fun T hT hn => ?_⟩
  have hH : T.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hT
  obtain ⟨u, h1, h2, hT'⟩ : ∃ u : Mat ℝ d, star u * u = 1 ∧ u * star u = 1 ∧
      T = u * diagonal hH.eigenvalues * star u := by
    refine ⟨hH.eigenvectorUnitary, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, ?_⟩
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    simp
  generalize hH.eigenvalues = l at hT'
  have hc := fun X => trace_det_orthogonal_conj u X h1 h2
  have htr : T.trace = ∑ i, l i := by rw [hT', (hc _).1, trace_diagonal]
  have hsq : T * T = u * (diagonal l * diagonal l) * star u := by
    rw [hT']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star u) u, h1, Matrix.one_mul]
  have htr2 : (T * T).trace = ∑ i, l i ^ 2 := by
    rw [hsq, (hc _).1, diagonal_mul_diagonal, trace_diagonal]; simp [sq]
  have hone : 1 + T = u * diagonal (fun i => 1 + l i) * star u := by
    have : diagonal (fun i => 1 + l i) = 1 + diagonal l := by
      ext i j
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h2, hT']
  have hdet : (1 + T).det = ∏ i, (1 + l i) := by
    rw [hone, (hc _).2, det_diagonal]
  have hnm0 : 0 ≤ nm T := matrixNorm_nonneg₅ T
  have hsum2 : ∑ i, l i ^ 2 ≤ nm T ^ 2 := by
    rw [← htr2]
    calc (T * T).trace ≤ |(T * T).trace| := le_abs_self _
      _ ≤ nm (T * T) := abs_trace_le_matrixNorm _
      _ ≤ nm T * nm T := matrixNorm_mul_le₄ _ _
      _ = nm T ^ 2 := by ring
  have hl : ∀ i, |l i| ≤ nm T := fun i => by
    have h3 : l i ^ 2 ≤ nm T ^ 2 := le_trans (Finset.single_le_sum (f := fun j => l j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hsum2
    exact (sq_le_sq.mp h3).trans (le_of_eq (abs_of_nonneg hnm0))
  have hl2 : ∀ i, |l i| ≤ 1 / 2 := fun i => (hl i).trans hn
  have hpos : ∀ i, 0 < 1 + l i := fun i => by
    have := neg_abs_le (l i); linarith [hl2 i]
  refine ⟨by rw [hdet]; exact Finset.prod_pos fun i _ => hpos i, ?_⟩
  rw [hdet, Real.log_prod (fun i _ => (hpos i).ne'), htr, htr2]
  have hcube : ∑ i, |l i| ^ 3 ≤ d * nm T ^ 3 := by
    calc ∑ i, |l i| ^ 3 ≤ ∑ _i : Fin d, nm T ^ 3 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hl i) 3
      _ = d * nm T ^ 3 := by simp
  have hlog : ∑ i, (l i - l i ^ 2 / 2 - 2 * |l i| ^ 3) ≤ ∑ i, Real.log (1 + l i) :=
    Finset.sum_le_sum fun i _ => sub_sq_sub_cube_le_log_one_add (hl2 i)
  have hsplit : ∑ i, (l i - l i ^ 2 / 2 - 2 * |l i| ^ 3)
      = ∑ i, l i - (∑ i, l i ^ 2) / 2 - 2 * ∑ i, |l i| ^ 3 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  linarith


theorem le_logGramDet_second_order (n d : ℕ) (A : ℝ) : ∃ (r₀ C : ℝ), 0 < r₀ ∧ ∀ (e : Fin d → Mat ℝ n) (s Z : Mat ℝ n)
    (r : ℝ), Orth e → IsUnit s → Zᵀ = Z → 0 ≤ r → r ≤ r₀ → nm Z ≤ A * r →
    nm (sᵀ * s - (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) ≤ A * r ^ 3 →
    nm ((sᵀ * s)⁻¹ - (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) ≤ A * r ^ 3 →
    ∑ i, ip (e i) (Z * e i - e i * Z) + AdjointOffFrameNormSq e Z - C * r ^ 3 ≤ uu e s := by
  obtain ⟨C₁, hC₁⟩ := log_det_ge d
  obtain ⟨A₁, hA₁, hAA⟩ : ∃ x : ℝ, 0 ≤ x ∧ A ≤ x := ⟨max A 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C₂, hC₂, hCC⟩ : ∃ x : ℝ, 0 ≤ x ∧ C₁ ≤ x :=
    ⟨max C₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨N, hNe⟩ : ∃ x : ℝ, x = n * n := ⟨_, rfl⟩
  have hN : 0 ≤ N := by rw [hNe]; positivity
  have hn1 : 0 ≤ nm (1 : Mat ℝ n) := matrixNorm_nonneg₅ _
  obtain ⟨K, hKe⟩ : ∃ x : ℝ, x = N * (4 * (2 * A₁ ^ 3 + A₁ ^ 4)
      + A₁ * (A₁ + (nm (1 : Mat ℝ n) + 2 * A₁ + 2 * A₁ ^ 2))
      + (nm (1 : Mat ℝ n) + 2 * A₁ + 2 * A₁ ^ 2) * A₁) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKe]; positivity
  obtain ⟨K1, hK1e⟩ : ∃ x : ℝ, x = 4 * N * N * A₁ := ⟨_, rfl⟩
  obtain ⟨K2, hK2e⟩ : ∃ x : ℝ, x = 8 * N * N * A₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨K3, hK3e⟩ : ∃ x : ℝ, x = N * K := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by rw [hK1e]; positivity
  have hK2 : 0 ≤ K2 := by rw [hK2e]; positivity
  have hK3 : 0 ≤ K3 := by rw [hK3e]; positivity
  obtain ⟨D, hDe⟩ : ∃ x : ℝ, x = d * d := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDe]; positivity
  obtain ⟨Kt, hKte⟩ : ∃ x : ℝ, x = D * (K1 + K2 + K3) := ⟨_, rfl⟩
  have hKt : 0 ≤ Kt := by rw [hKte]; positivity
  refine ⟨min 1 (1 / (2 * Kt + 1)), D * K3 / 2
    + (2 * (D * K1) * (D * (K2 + K3)) + (D * (K2 + K3)) ^ 2) / 4 + C₂ * Kt ^ 3 / 2,
    lt_min one_pos (by positivity), ?_⟩
  intro e s Z r he _ hZ hr0 hrr hz hP hQ
  have hr1 : r ≤ 1 := hrr.trans (min_le_left _ _)
  have hrK : Kt * r ≤ 1 / 2 := by
    have h := hrr.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith
  have hz0 := matrixNorm_nonneg₅ Z
  have hzA : nm Z ≤ A₁ * r := hz.trans (mul_le_mul_of_nonneg_right hAA hr0)
  have hPA : nm (sᵀ * s - (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) ≤ A₁ * r ^ 3 :=
    hP.trans (mul_le_mul_of_nonneg_right hAA (by positivity))
  have hQA : nm ((sᵀ * s)⁻¹ - (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) ≤ A₁ * r ^ 3 :=
    hQ.trans (mul_le_mul_of_nonneg_right hAA (by positivity))
  have heN : ∀ i, nm (e i) ≤ N := fun i => by
    have := matrixNorm_le_sq_mul_of_entry_le (e i) 1 (abs_entry_le_one_of_orthonormal he i); rw [hNe]; simpa using this
  have hrem : ∀ j, nm (sᵀ * s * e j * (sᵀ * s)⁻¹ - e j - (2 : ℝ) • (Z * e j - e j * Z)
      - (2 : ℝ) • (Z * (Z * e j - e j * Z) - (Z * e j - e j * Z) * Z)) ≤ K * r ^ 3 := fun j => by
    rw [conj_second_order_remainder_eq, hKe]
    exact (matrixNorm_conj_remainder_le _ _ _ _).trans (remainder_polynomial_le_mul_cube hz0 hzA (matrixNorm_nonneg₅ _) hPA (matrixNorm_nonneg₅ _) hQA
      (matrixNorm_nonneg₅ _) (heN j) hn1 hA₁ hr0 hr1)
  obtain ⟨G, hG⟩ : ∃ X : Mat ℝ d, X = of fun i j => ip (s * e i * s⁻¹) (s * e j * s⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ X : Mat ℝ d, X = G - 1 := ⟨_, rfl⟩
  have huu : uu e s = Real.log (1 + T).det / 2 := by
    have h1G : 1 + T = G := by rw [hT]; abel
    rw [h1G, hG]; rfl
  obtain ⟨av, hav⟩ : ∃ X : Mat ℝ d, X = of fun i j => 2 * ip (e i) (Z * e j - e j * Z) :=
    ⟨_, rfl⟩
  obtain ⟨bv, hbv⟩ : ∃ X : Mat ℝ d, X = of fun i j =>
      2 * ip (e i) (Z * (Z * e j - e j * Z) - (Z * e j - e j * Z) * Z) := ⟨_, rfl⟩
  have hTs : Tᵀ = T := by
    rw [hT, Matrix.transpose_sub, Matrix.transpose_one]
    congr 1
    rw [hG]; ext i j; exact matrixInner_comm _ _
  have hcv : ∀ i j, (T - av - bv) i j = ip (e i) (sᵀ * s * e j * (sᵀ * s)⁻¹ - e j
      - (2 : ℝ) • (Z * e j - e j * Z)
      - (2 : ℝ) • (Z * (Z * e j - e j * Z) - (Z * e j - e j * Z) * Z)) := by
    intro i j
    rw [matrixInner_sub_right, matrixInner_sub_right, matrixInner_sub_right, matrixInner_smul_snd, matrixInner_smul_snd, ← matrixInner_conj_conj, he i j]
    simp [hT, hG, hav, hbv, Matrix.one_apply]
  have hcomm : ∀ X Y : Mat ℝ n, nm (X * Y - Y * X) ≤ 2 * nm X * nm Y := fun X Y => by
    have := matrixNorm_sub_le (X * Y) (Y * X); have := matrixNorm_mul_le₄ X Y; have := matrixNorm_mul_le₄ Y X; linarith
  have hc1 : ∀ j, nm (Z * e j - e j * Z) ≤ 2 * (A₁ * r) * N := fun j =>
    (hcomm Z (e j)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hzA (by norm_num)) (heN j)
      (matrixNorm_nonneg₅ _) (by positivity))
  have havE : ∀ i j, |av i j| ≤ K1 * r := fun i j => by
    rw [hav, Matrix.of_apply, abs_mul, abs_two, hK1e]
    have h1 := abs_matrixInner_le_matrixNorm_mul (e i) (Z * e j - e j * Z)
    have h3 : nm (e i) * nm (Z * e j - e j * Z) ≤ N * (2 * (A₁ * r) * N) :=
      mul_le_mul (heN i) (hc1 j) (matrixNorm_nonneg₅ _) hN
    linarith
  have hbvE : ∀ i j, |bv i j| ≤ K2 * r ^ 2 := fun i j => by
    rw [hbv, Matrix.of_apply, abs_mul, abs_two, hK2e]
    have h1 := abs_matrixInner_le_matrixNorm_mul (e i) (Z * (Z * e j - e j * Z) - (Z * e j - e j * Z) * Z)
    have h2 := hcomm Z (Z * e j - e j * Z)
    have h5 : 2 * nm Z * nm (Z * e j - e j * Z) ≤ 2 * (A₁ * r) * (2 * (A₁ * r) * N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hzA (by norm_num)) (hc1 j) (matrixNorm_nonneg₅ _)
        (by positivity)
    have h3 : nm (e i) * nm (Z * (Z * e j - e j * Z) - (Z * e j - e j * Z) * Z)
        ≤ N * (2 * (A₁ * r) * (2 * (A₁ * r) * N)) :=
      mul_le_mul (heN i) (h2.trans h5) (matrixNorm_nonneg₅ _) hN
    linarith
  have hcvE : ∀ i j, |(T - av - bv) i j| ≤ K3 * r ^ 3 := fun i j => by
    rw [hcv, hK3e]
    refine (abs_matrixInner_le_matrixNorm_mul _ _).trans ?_
    exact (mul_le_mul (heN i) (hrem j) (matrixNorm_nonneg₅ _) hN).trans (le_of_eq (by ring))
  have hav_nm : nm av ≤ D * (K1 * r) := by rw [hDe]; exact matrixNorm_le_sq_mul_of_entry_le av _ havE
  have hbv_nm : nm bv ≤ D * (K2 * r ^ 2) := by rw [hDe]; exact matrixNorm_le_sq_mul_of_entry_le bv _ hbvE
  have hcv_nm : nm (T - av - bv) ≤ D * (K3 * r ^ 3) := by
    rw [hDe]; exact matrixNorm_le_sq_mul_of_entry_le _ _ hcvE
  have hDK2 := mul_le_mul_of_nonneg_left hr2 (mul_nonneg hD hK2)
  have hDK3 := mul_le_mul_of_nonneg_left (hr3.trans hr2) (mul_nonneg hD hK3)
  have hDK3' := mul_le_mul_of_nonneg_left hr3 (mul_nonneg hD hK3)
  have hnmT : nm T ≤ Kt * r := by
    have hTw : T = av + (bv + (T - av - bv)) := by abel
    have h := nm_add av (bv + (T - av - bv))
    have h' := nm_add bv (T - av - bv)
    rw [← hTw] at h
    rw [hKte]
    linarith
  obtain ⟨-, hlog⟩ := hC₁ T hTs (hnmT.trans hrK)
  have hw : nm (T - av) ≤ D * (K2 + K3) * r ^ 2 := by
    have hw' : T - av = bv + (T - av - bv) := by abel
    rw [hw']
    have := nm_add bv (T - av - bv)
    linarith
  have hrest : |(av * (T - av) + (T - av) * av + (T - av) * (T - av)).trace|
      ≤ (2 * (D * K1) * (D * (K2 + K3)) + (D * (K2 + K3)) ^ 2) * r ^ 3 := by
    refine (abs_trace_le_matrixNorm _).trans ?_
    have h1 := nm_add (av * (T - av) + (T - av) * av) ((T - av) * (T - av))
    have h2 := nm_add (av * (T - av)) ((T - av) * av)
    have h3 := matrixNorm_mul_le₄ av (T - av)
    have h4 := matrixNorm_mul_le₄ (T - av) av
    have h5 := matrixNorm_mul_le₄ (T - av) (T - av)
    have h6 : nm av * nm (T - av) ≤ (D * (K1 * r)) * (D * (K2 + K3) * r ^ 2) :=
      mul_le_mul hav_nm hw (matrixNorm_nonneg₅ _) (by positivity)
    have h7 : nm (T - av) * nm (T - av) ≤ (D * (K2 + K3) * r ^ 2) * (D * (K2 + K3) * r ^ 2) :=
      mul_le_mul hw hw (matrixNorm_nonneg₅ _) (by positivity)
    have h8 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
    have h9 : (D * (K2 + K3)) ^ 2 * r ^ 4 ≤ (D * (K2 + K3)) ^ 2 * r ^ 3 :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h10 : nm av * nm (T - av) = nm (T - av) * nm av := mul_comm _ _
    linarith
  have hTT : T * T = av * av + (av * (T - av) + (T - av) * av + (T - av) * (T - av)) := by
    noncomm_ring
  have htrTT : (T * T).trace = (av * av).trace
      + (av * (T - av) + (T - av) * av + (T - av) * (T - av)).trace := by
    rw [hTT, Matrix.trace_add]
  have htrT : T.trace = av.trace + bv.trace + (T - av - bv).trace := by
    rw [← Matrix.trace_add, ← Matrix.trace_add]; congr 1; abel
  have htra : av.trace = 2 * ∑ i, ip (e i) (Z * e i - e i * Z) := by
    rw [hav, Finset.mul_sum]; rfl
  have htrb : bv.trace = 2 * ∑ i, ip (Z * e i - e i * Z) (Z * e i - e i * Z) := by
    rw [hbv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show 2 * ip (e i) (Z * (Z * e i - e i * Z) - (Z * e i - e i * Z) * Z) = _
    rw [matrixInner_commutator_symm hZ]
  have htraa : (av * av).trace = 4 * ∑ i, ∑ j, ip (e j) (Z * e i - e i * Z) ^ 2 := by
    rw [hav, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ∑ j, (2 * ip (e i) (Z * e j - e j * Z)) * (2 * ip (e j) (Z * e i - e i * Z)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matrixInner_commutator_symm hZ (e i) (e j), matrixInner_comm (Z * e i - e i * Z) (e j)]
    ring
  have hcube : C₁ * nm T ^ 3 ≤ C₂ * Kt ^ 3 * r ^ 3 := by
    have h1 : nm T ^ 3 ≤ (Kt * r) ^ 3 := pow_le_pow_left₀ (matrixNorm_nonneg₅ _) hnmT 3
    calc C₁ * nm T ^ 3 ≤ C₂ * nm T ^ 3 :=
          mul_le_mul_of_nonneg_right hCC (pow_nonneg (matrixNorm_nonneg₅ _) 3)
      _ ≤ C₂ * (Kt * r) ^ 3 := mul_le_mul_of_nonneg_left h1 hC₂
      _ = C₂ * Kt ^ 3 * r ^ 3 := by ring
  have hQf : AdjointOffFrameNormSq e Z = ∑ i, ip (Z * e i - e i * Z) (Z * e i - e i * Z)
      - ∑ i, ∑ j, ip (e j) (Z * e i - e i * Z) ^ 2 := rfl
  rw [huu, hQf]
  have hrestl := (abs_le.mp hrest).2
  have hcvl := (abs_le.mp ((abs_trace_le_matrixNorm (T - av - bv)).trans hcv_nm)).1
  linarith

end MumfordTateTateForms
