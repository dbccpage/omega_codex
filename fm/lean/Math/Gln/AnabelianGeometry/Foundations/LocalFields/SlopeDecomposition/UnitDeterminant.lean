import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.LatticeBasis
import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.SemilinearIterates
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K} {π : K}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def hasSlopeDecomposition (si : K ≃+* K) (π : K) (G : Matrix ι ι K) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (P : Matrix ι μ K) (P' : Matrix μ ι K) (U V : Matrix μ μ K)
    (s : μ → ℤ), P * P' = 1 ∧ P' * P = 1 ∧ U * V = 1 ∧
    (∀ i j, ‖U i j‖ ≤ 1 ∧ ‖V i j‖ ≤ 1 ∧ (s i ≠ s j → U i j = 0)) ∧
    G * P.map si = P * (Matrix.diagonal (fun i => π ^ s i) * U)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem matrix_map_mul_si {μ : Type} (X : Matrix ι κ K) (Y : Matrix κ μ K) : (X * Y).map si = X.map si * Y.map si :=
  Matrix.map_mul (f := si)

theorem hasSlopeDecomposition_conj {G : Matrix ι ι K} {M : Matrix κ κ K} {Q : Matrix ι κ K} {Q' : Matrix κ ι K}
    (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) (h : G * Q.map si = Q * M) (H : hasSlopeDecomposition si π M) : hasSlopeDecomposition si π G := by
  obtain ⟨μ, _, _, P, P', U, V, s, a, b, c, d, e⟩ := H
  refine ⟨μ, _, _, Q * P, P' * Q', U, V, s, ?_, ?_, c, d, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, a, Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', h2, Matrix.one_mul, b]
  · rw [matrix_map_mul_si, ← Matrix.mul_assoc, h, Matrix.mul_assoc, e, Matrix.mul_assoc]

theorem hasSlopeDecomposition_fromBlocks {A : Matrix ι ι K} {C : Matrix κ κ K} (HA : hasSlopeDecomposition si π A) (HC : hasSlopeDecomposition si π C) :
    hasSlopeDecomposition si π (fromBlocks A 0 0 C) := by
  obtain ⟨μ, _, _, P, P', U, V, s, a, b, c, d, e⟩ := HA
  obtain ⟨ν, _, _, Q, Q', X, Y, t, a', b', c', d', e'⟩ := HC
  refine ⟨μ ⊕ ν, inferInstance, inferInstance, fromBlocks P 0 0 Q, fromBlocks P' 0 0 Q', fromBlocks U 0 0 X,
    fromBlocks V 0 0 Y, Sum.elim s t, ?_, ?_, ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply, a, a']
  · simp [fromBlocks_multiply, b, b']
  · simp [fromBlocks_multiply, c, c']
  · rintro (i | i) (j | j)
    exacts [d i j, by simp, by simp, d' i j]
  · have : (fun i => π ^ Sum.elim s t i) = Sum.elim (fun i => π ^ s i) fun i => π ^ t i := by
      funext i; cases i <;> rfl
    rw [this, ← fromBlocks_diagonal]
    simp [fromBlocks_multiply, fromBlocks_map, e, e', -fromBlocks_diagonal]

theorem norm_det_map_si (hs : ∀ x, ‖si x‖ = ‖x‖) (P : Matrix ι ι K) : ‖(P.map si).det‖ = ‖P.det‖ := by
  rw [← hs P.det, RingEquiv.map_det]; rfl

theorem not_tendsto_semilinearMulVec_iterate_of_norm_det (hs : ∀ x, ‖si x‖ = ‖x‖) [Nonempty ι] {M : Matrix ι ι K} (hd : ‖M.det‖ = 1)
    (H : ∀ v, Tendsto (fun n => (semilinearMulVec si M)^[n] v) atTop (nhds 0)) : False := by
  let Y : ℕ → Matrix ι ι K := fun n => Matrix.of fun i j => (semilinearMulVec si M)^[n] (Pi.single j 1) i
  have y1 : ∀ n, ‖(Y n).det‖ = 1 := fun n => by
    induction n with
    | zero =>
      have : Y 0 = 1 := by ext i j; simp [Y, Pi.single_apply, Matrix.one_apply]
      simp [this]
    | succ n ih =>
      have : Y (n + 1) = M * (Y n).map si := by
        ext i j; simp only [Y, Function.iterate_succ_apply']; rfl
      rw [this, det_mul, norm_mul, norm_det_map_si hs, ih, hd, one_mul]
  have y0 : Tendsto Y atTop (nhds 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 (H _) i
  have := ((continuous_id.matrix_det.norm.tendsto (0 : Matrix ι ι K)).comp y0).congr y1
  simp at this

variable [IsUltrametricDist K]

theorem hasSlopeDecomposition_zpow_smul (hs : ∀ x, ‖si x‖ = ‖x‖) (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
    (hv : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n) {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hd : ‖M.det‖ = 1)
    {C : ℝ} (H : ∀ j y, ‖y‖ ≤ C * ‖(semilinearMulVec si M)^[j] y‖) (s : ℤ) : hasSlopeDecomposition si π (π ^ s • M) := by
  have bj := semilinearMulVec_bijective_of_isUnit (si := si) ((Matrix.isUnit_iff_isUnit_det M).2
    (Ne.isUnit (by rintro h; simp [h] at hd)))
  set φ := semilinearMulVec si M with hφ
  have sm := iterate_smul_of_semilinear φ (semilinearMulVec_smul₂ M)
  obtain ⟨m, P, inj, hP⟩ := exists_lattice_basis_matrix₂ h0 h1 hv (fun v : Fin n → K => ∀ j, ∃ y, φ^[j] y = v ∧ ∀ i, ‖y i‖ ≤ 1)
    (fun j => ⟨0, iterate_map_zero _ _, by simp⟩)
    (fun x y hx hy j => by
      obtain ⟨a, rfl, ha⟩ := hx j
      obtain ⟨b, rfl, hb⟩ := hy j
      exact ⟨a + b, iterate_map_add _ _ _ _, fun i =>
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) (hb i))⟩)
    (fun c x hc hx j => by
      obtain ⟨a, rfl, ha⟩ := hx j
      obtain ⟨c, rfl⟩ := si.surjective.iterate j c
      rw [norm_iterate_eq hs] at hc
      exact ⟨c • a, sm _ _ _, fun i => by
        rw [Pi.smul_apply, norm_smul]; exact mul_le_one₀ hc (norm_nonneg _) (ha i)⟩)
    (fun x hx => by obtain ⟨a, rfl, ha⟩ := hx 0; exact ha)
  obtain ⟨P', p1, p2⟩ := exists_inverse_of_bijective_mulVec P ⟨inj, fun v => by
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm K (|C| * ‖v‖)
    have c0 : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hc
    obtain ⟨x, -, hx⟩ := (hP (c⁻¹ • v)).1 fun j => by
      obtain ⟨y, hy⟩ := (bj.iterate j).2 (c⁻¹ • v)
      refine ⟨y, hy, fun i => (norm_le_pi_norm y i).trans ((H j y).trans ?_)⟩
      rw [hy, norm_smul, norm_inv, mul_left_comm, inv_mul_le_iff₀ c0, mul_one]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans hc.le
    exact ⟨c • x, by rw [Matrix.mulVec_smul, hx, smul_inv_smul₀ (norm_pos_iff.1 c0)]⟩⟩
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨Matrix.indexEquivOfInv p1 p2⟩
  have ex : ∀ j, ∃ x : Fin n → K, (∀ i, ‖x i‖ ≤ 1) ∧ φ (P *ᵥ x) = P *ᵥ Pi.single j 1 := fun j => by
    have h := (hP _).2 ⟨Pi.single j 1, fun i => by rw [Pi.single_apply]; split_ifs <;> simp, rfl⟩
    obtain ⟨y, hy⟩ := bj.2 (P *ᵥ Pi.single j 1)
    obtain ⟨x, hx, rfl⟩ := (hP y).1 fun k => by
      obtain ⟨z, hz, hz'⟩ := h (k + 1)
      exact ⟨z, bj.1 (by rw [hy, ← hz, Function.iterate_succ_apply']), hz'⟩
    exact ⟨x, hx, hy⟩
  choose x hx ex using ex
  let V : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => si (x j i)
  have e1 : M * P.map si * V = P := by
    ext i j
    have := congrFun (ex j) i
    rw [hφ, semilinearMulVec_eq, map_mulVec_eq_map_mulVec_map₂, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
    exact this
  have e2 : P' * (M * P.map si) * V = 1 := by rw [Matrix.mul_assoc, e1, p2]
  have hV : ∀ i j, ‖V i j‖ ≤ 1 := fun i j => (hs _).trans_le (hx j i)
  have dV : ‖V.det‖ = 1 := by
    have a := congrArg (fun X => ‖Matrix.det X‖) e2
    have b := congrArg (fun X => ‖Matrix.det X‖) p2
    simp only [det_mul, norm_mul, norm_det_map_si hs, hd, det_one, norm_one, one_mul] at a b
    rwa [b, one_mul] at a
  refine ⟨Fin n, inferInstance, inferInstance, P, P', _, V, fun _ => s, p1, p2, e2, fun i j =>
    ⟨norm_inv_apply_le_one_of_norm_det_eq_one₂ V _ (mul_eq_one_comm.1 e2) hV dV i j, hV i j, fun h => (h rfl).elim⟩, ?_⟩
  rw [← Matrix.smul_eq_diagonal_mul, Matrix.mul_smul, ← Matrix.mul_assoc, p1, Matrix.one_mul, Matrix.smul_mul]

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
