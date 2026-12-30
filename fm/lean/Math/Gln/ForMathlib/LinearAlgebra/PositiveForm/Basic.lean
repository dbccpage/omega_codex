import Gln.ForMathlib.Compatibility02.Lemmas

open Filter Topology
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {m n R 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

theorem dotProduct_transpose_mul_mul_mulVec [CommSemiring R] (Q : Matrix m m R) (B : Matrix m n R)
    (u v : n → R) : u ⬝ᵥ (Bᵀ * Q * B) *ᵥ v = B *ᵥ u ⬝ᵥ Q *ᵥ B *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem mulVec_dotProduct_of_adjoint [CommSemiring R] {Q A A' : Matrix n n R}
    (adjoint : Aᵀ * Q = Q * A') (u v : n → R) : A *ᵥ u ⬝ᵥ Q *ᵥ v = u ⬝ᵥ Q *ᵥ A' *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, adjoint, mulVec_mulVec]

theorem IsSymm.sub_dotProduct_mulVec_sub [CommRing R] {S : Matrix n n R} (hS : S.IsSymm)
    (u v : n → R) :
    (u - v) ⬝ᵥ S *ᵥ (u - v) = u ⬝ᵥ S *ᵥ u - 2 * (v ⬝ᵥ S *ᵥ u) + v ⬝ᵥ S *ᵥ v := by
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub,
    hS.dotProduct_mulVec_comm (x := u) (y := v)]
  ring

theorem PosSemidef.map_ofReal {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
    (Y.map Complex.ofReal).PosSemidef := by
  classical
  obtain ⟨U, rfl : Y = Uᴴ * U⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hY.nonneg
  convert posSemidef_conjTranspose_mul_self (U.map Complex.ofReal)
  ext i j
  simp [Matrix.mul_apply]

theorem PosSemidef.dotProduct_mulVec_sq_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (u v : n → ℝ) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v

theorem PosSemidef.bessel {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {u v : n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (orthogonal : v ⬝ᵥ Q *ᵥ u = 0) (short : ε * (u ⬝ᵥ Q *ᵥ u) ≤ v ⬝ᵥ Q *ᵥ v) (a : n → ℝ) :
    (a ⬝ᵥ Q *ᵥ v) ^ 2 + ε * (a ⬝ᵥ Q *ᵥ u) ^ 2 ≤ (a ⬝ᵥ Q *ᵥ a) * (v ⬝ᵥ Q *ᵥ v) := by
  set x := a ⬝ᵥ Q *ᵥ v
  set y := a ⬝ᵥ Q *ᵥ u
  let b := x • v + (ε * y) • u
  have nonneg (w) : 0 ≤ w ⬝ᵥ Q *ᵥ w := hQ.dotProduct_mulVec_nonneg w
  have length : b ⬝ᵥ Q *ᵥ b = x ^ 2 * (v ⬝ᵥ Q *ᵥ v) + ε * y ^ 2 * (ε * (u ⬝ᵥ Q *ᵥ u)) := by
    simp [b, mulVec_add, mulVec_smul, orthogonal,
      hQ.isHermitian.isSymm.dotProduct_mulVec_comm (x := u) (y := v)]
    ring
  have schwarz := calc (x ^ 2 + ε * y ^ 2) ^ 2
    _ = (a ⬝ᵥ Q *ᵥ b) ^ 2 := by simp [b, x, y, mulVec_add, mulVec_smul, sq, mul_assoc]
    _ ≤ (a ⬝ᵥ Q *ᵥ a) * ((x ^ 2 + ε * y ^ 2) * (v ⬝ᵥ Q *ᵥ v)) := by
      grw [hQ.dotProduct_mulVec_sq_le, length, short, add_mul]
      exact nonneg a
  nlinarith [mul_nonneg (nonneg a) (nonneg v)]

theorem PosSemidef.abs_apply_le {H : Matrix n n ℝ} (hH : H.PosSemidef) {b : ℝ}
    (diag_le : ∀ i, H i i ≤ b) (i j : n) : |H i j| ≤ b := by
  classical
  have schwarz : H i j ^ 2 ≤ H i i * H j j := by
    simpa using hH.dotProduct_mulVec_sq_le (Pi.single i 1) (Pi.single j 1)
  have nonneg := hH.diag_nonneg.trans (diag_le i)
  refine abs_le_of_sq_le_sq ?_ nonneg
  grw [schwarz, diag_le i, diag_le j, sq]
  exact hH.diag_nonneg

theorem PosSemidef.add_dotProduct_mulVec_add_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (u v : n → ℝ) : (u + v) ⬝ᵥ Q *ᵥ (u + v) ≤ 2 * (u ⬝ᵥ Q *ᵥ u + v ⬝ᵥ Q *ᵥ v) := by
  have nonneg := hQ.dotProduct_mulVec_nonneg (u - v)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct] at nonneg ⊢
  linarith

section Inverse

variable [DecidableEq n] {Q : Matrix n n ℝ}

theorem PosDef.mulVec_inv_mulVec (hQ : Q.PosDef) (v : n → ℝ) : Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]

theorem PosDef.dotProduct_sq_le_inv_mul (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [hQ.mulVec_inv_mulVec, dotProduct_comm _ v, mul_comm]
    using hQ.posSemidef.dotProduct_mulVec_sq_le x (Q⁻¹ *ᵥ v)

theorem PosDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec (hQ : Q.PosDef) (x : n → ℝ) (i : n) :
    x i ^ 2 ≤ Q⁻¹ i i * (x ⬝ᵥ Q *ᵥ x) := by
  simpa using hQ.dotProduct_sq_le_inv_mul (Pi.single i 1) x

theorem PosDef.isCompact_setOf_dotProduct_le (hQ : Q.PosDef) (b : ℝ) :
    IsCompact {v | v ⬝ᵥ Q *ᵥ v ≤ b} := by
  refine (isCompact_univ_pi fun i ↦ isCompact_closedBall (0 : ℝ) √(Q⁻¹ i i * b)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun v hv i _ ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact Real.abs_le_sqrt
    ((hQ.sq_apply_le_inv_diag_mul_dotProduct_mulVec v i).trans
      (mul_le_mul_of_nonneg_left hv hQ.inv.diag_pos.le))

theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef)
    (x : n → ℝ) : x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [hQ.dotProduct_sq_le_inv_mul (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl

theorem PosDef.dotProduct_inv_mulVec_le_mul {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (le : ∀ v, v ⬝ᵥ A *ᵥ v ≤ c * (v ⬝ᵥ B *ᵥ v)) (e : n → ℝ) :
    e ⬝ᵥ B⁻¹ *ᵥ e ≤ c * (e ⬝ᵥ A⁻¹ *ᵥ e) := by
  have nonneg : 0 ≤ e ⬝ᵥ A⁻¹ *ᵥ e := hA.inv.posSemidef.dotProduct_mulVec_nonneg e
  have schwarz : (e ⬝ᵥ B⁻¹ *ᵥ e) ^ 2 ≤ (e ⬝ᵥ A⁻¹ *ᵥ e) * (c * (e ⬝ᵥ B⁻¹ *ᵥ e)) := by
    grw [hA.dotProduct_sq_le_inv_mul e, le, hB.mulVec_inv_mulVec, dotProduct_comm _ e]
  nlinarith [mul_nonneg hc nonneg]

end Inverse

theorem PosDef.exists_pos_mul_dotProduct_self_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  refine ⟨c, pos, fun v ↦ ?_⟩
  have le : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using hQ.dotProduct_mulVec_le_trace_mul .one v
  grw [le, ← mul_assoc, mul_comm c, small, one_mul]
  exact hQ.posSemidef.dotProduct_mulVec_nonneg v

theorem PosDef.eventually_le_two_mul {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∀ᶠ Q' in 𝓝 Q, ∀ v, v ⬝ᵥ Q *ᵥ v ≤ 2 * (v ⬝ᵥ Q' *ᵥ v) := by
  classical
  have small : ∀ᶠ Q' in 𝓝 Q, (Q⁻¹ * ((Q - Q')ᵀ * Q⁻¹ * (Q - Q'))).trace ≤ 4⁻¹ :=
    (Continuous.tendsto (by fun_prop) Q).eventually_le_const (by simp)
  filter_upwards [small] with Q' small v
  set D := Q - Q'
  have nonneg : 0 ≤ v ⬝ᵥ Q *ᵥ v := hQ.posSemidef.dotProduct_mulVec_nonneg v
  have gram : (Dᵀ * Q⁻¹ * D).PosSemidef := hQ.inv.posSemidef.conjTranspose_mul_mul_same D
  have close : v ⬝ᵥ D *ᵥ v ≤ v ⬝ᵥ Q *ᵥ v / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    grw [dotProduct_comm, hQ.dotProduct_sq_le_inv_mul, ← dotProduct_transpose_mul_mul_mulVec,
      hQ.dotProduct_mulVec_le_trace_mul gram, small]
    exact le_of_eq (by ring)
  rw [sub_mulVec, dotProduct_sub] at close
  linarith

theorem PosDef.eventually_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosDef := by
  filter_upwards [hA.eventually_le_two_mul] with B le hB
  exact .of_dotProduct_mulVec_pos hB fun x hx ↦
    pos_of_mul_pos_right ((hA.dotProduct_mulVec_pos hx).trans_le (le x)) zero_le_two

theorem PosDef.of_isPreconnected [DecidableEq n] {X : Type*} [TopologicalSpace X]
    {A : X → Matrix n n ℝ}
    {C : Set X} (connected : IsPreconnected C) (continuous : Continuous A)
    (symm : ∀ z ∈ C, (A z).IsHermitian) (unit : ∀ z ∈ C, IsUnit (A z)) {x y : X} (hx : x ∈ C)
    (hy : y ∈ C) (pos : (A x).PosDef) : (A y).PosDef := by
  have := Subtype.preconnectedSpace connected
  replace continuous : Continuous fun z : C ↦ A z := by fun_prop
  have isOpen : IsOpen {z : C | (A z).PosDef} := isOpen_iff_eventually.2 fun z hz ↦
    (continuous.continuousAt.eventually hz.eventually_posDef).mono fun z' pos ↦ pos (symm z' z'.2)
  have semidefinite : {z : C | (A z).PosDef} = {z : C | (A z).PosSemidef} :=
    Set.ext fun z ↦ ⟨posSemidef, fun nonneg ↦ nonneg.posDef_iff_isUnit.2 (unit z z.2)⟩
  have isClosed : IsClosed {z : C | (A z).PosDef} :=
    semidefinite ▸ isClosed_setOfPred_posSemidef.preimage continuous
  exact (IsClopen.eq_univ ⟨isClosed, isOpen⟩ ⟨⟨x, hx⟩, pos⟩).ge (Set.mem_univ ⟨y, hy⟩)

theorem mul_preserves_bilinForm [CommRing R] {E g h : Matrix n n R} (hg : gᵀ * E * g = E)
    (hh : hᵀ * E * h = E) : (g * h)ᵀ * E * (g * h) = E :=
  calc (g * h)ᵀ * E * (g * h) = hᵀ * (gᵀ * E * g) * h := by simp only [transpose_mul, mul_assoc]
    _ = E := by rw [hg, hh]

theorem transpose_mul_mul_of_mul_eq_one [DecidableEq n] [CommRing R] {E g h : Matrix n n R}
    (hg : gᵀ * E * g = E) (inv : g * h = 1) : hᵀ * E * h = E :=
  calc hᵀ * E * h = hᵀ * (gᵀ * E * g) * h := by rw [hg]
    _ = (g * h)ᵀ * E * (g * h) := by simp only [transpose_mul, mul_assoc]
    _ = E := by simp [inv]

theorem mem_ker_sub_one_iff [DecidableEq n] [CommRing R] {g : Matrix n n R} {x : n → R} :
    x ∈ (g - 1).mulVecLin.ker ↔ g *ᵥ x = x := by
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]

end Matrix
