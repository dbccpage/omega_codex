import Mathlib
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.LtL_MC_D

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : Type} [Fintype n] [DecidableEq n]

theorem pow_rel (A Z : Matrix n n L) (c : ℕ) (h : A * Z = Z ^ c * A) (k : ℕ) : A * Z ^ k = Z ^ (c * k) * A := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_add, Nat.mul_succ]

theorem eig_pow (Z : Matrix n n L) (v : n → L) (η : L) (h : Z *ᵥ v = η • v) (k : ℕ) : (Z ^ k) *ᵥ v = η ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem eig_aeval (Z : Matrix n n L) (v : n → L) (η : L) (h : Z *ᵥ v = η • v) (q : K[X]) :
    (aeval Z q) *ᵥ v = aeval η q • v := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, algebraMap_smul]
  | add p r hp hr => rw [map_add, map_add, Matrix.add_mulVec, hp, hr, add_smul]
  | monomial k a ih =>
    have e1 : aeval Z (C a * X ^ (k + 1)) = aeval Z (C a * X ^ k) * Z := by rw [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X]
    have e2 : aeval η (C a * X ^ (k + 1)) = aeval η (C a * X ^ k) * η := by rw [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X]
    rw [e1, e2, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, mul_comm]

theorem exists_eig [IsAlgClosed L] (Z Y : Matrix n n L) (hc : Z * Y = Y * Z) (u : n → L) (hu : u ≠ 0) (hYu : Y *ᵥ u = 0) :
    ∃ (η : L) (v : n → L), v ≠ 0 ∧ Z *ᵥ v = η • v ∧ Y *ᵥ v = 0 := by
  let W := LinearMap.ker (Matrix.toLin' Y)
  have hm : ∀ x ∈ W, Matrix.toLin' Z x ∈ W := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  let f : Module.End L W := (Matrix.toLin' Z).restrict hm
  have huW : u ∈ W := by rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hYu
  haveI : Nontrivial W := ⟨⟨⟨u, huW⟩, 0, fun h => hu (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, x.1, fun h => hx.2 (Subtype.ext h), ?_, ?_⟩
  · have := congrArg Subtype.val hx.apply_eq_smul
    simpa [f, Matrix.toLin'_apply] using this
  · have := x.2
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this

theorem comm_aeval (Z Y : Matrix n n L) (h : Z * Y = Y * Z) (P : K[X]) : Z * aeval Y P = aeval Y P * Z := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  | add p r hp hr => rw [map_add, mul_add, add_mul, hp, hr]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X, ← mul_assoc, ih, mul_assoc, h, mul_assoc]

theorem vec_eq {v : n → L} (hv : v ≠ 0) {a b : L} (h : a • v = b • v) : a = b := by
  have : (a - b) • v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 this with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 hv

theorem main [IsAlgClosed L] (Z A B Mx : Matrix n n L) (N c : ℕ) (hN : 0 < N) (hZN : Z ^ N = 1) (hBA : B * A = 1)
    (hAZ : A * Z = Z ^ c * A) (q : K[X]) (hq : q = X ∨ q = X + X ^ (N - 1)) (hMx : Mx = aeval Z q)
    (hAM : A * Mx = Mx * A) (P : K[X]) (u : n → L) (hu : u ≠ 0) (hPu : aeval Mx P *ᵥ u = 0) :
    ∃ η : L, η ^ N = 1 ∧ (η ^ c = η ∨ η ^ c * η = 1) ∧ aeval (aeval η q) P = 0 := by
  have hZM : Z * Mx = Mx * Z := by
    have h1 := map_mul (aeval (R := K) Z) X q
    have h2 := map_mul (aeval (R := K) Z) q X
    rw [aeval_X] at h1 h2
    rw [hMx, ← h1, ← h2, mul_comm]
  obtain ⟨η, v, hv0, hZv, hYv⟩ := exists_eig Z (aeval Mx P) (comm_aeval Z Mx hZM P) u hu hPu
  have hAB : A * B = 1 := mul_eq_one_comm.1 hBA
  have hηN : η ^ N = 1 := by
    have := eig_pow Z v η hZv N
    rw [hZN, Matrix.one_mulVec] at this
    exact (vec_eq hv0 (by rw [one_smul]; exact this)).symm
  have hMv : Mx *ᵥ v = aeval η q • v := by rw [hMx]; exact eig_aeval Z v η hZv q
  refine ⟨η, hηN, ?_, ?_⟩
  · have cancel : ∀ U V : Matrix n n L, U * A = V * A → U = V := fun U V h => by
      rw [← mul_one U, ← mul_one V, ← hAB, ← mul_assoc, ← mul_assoc, h]
    rcases hq with rfl | rfl
    · left
      have hM : Mx = Z := by rw [hMx, aeval_X]
      have e : Z ^ c = Z := cancel _ _ (by rw [← hAZ, ← hM, hAM, hM])
      apply vec_eq hv0
      rw [← eig_pow Z v η hZv c, e, hZv]
    · have hM : Mx = Z + Z ^ (N - 1) := by rw [hMx, map_add, aeval_X, map_pow, aeval_X]
      have e : Z ^ c + Z ^ (c * (N - 1)) = Mx := cancel _ _ (by rw [add_mul, ← hAZ, ← pow_rel A Z c hAZ, ← mul_add, ← hM, hAM])
      have e2 : (η ^ c + (η ^ c) ^ (N - 1)) • v = (η + η ^ (N - 1)) • v := by
        rw [add_smul, add_smul, ← pow_mul, ← eig_pow Z v η hZv c, ← eig_pow Z v η hZv (c * (N - 1)), ← Matrix.add_mulVec, e,
          hM, Matrix.add_mulVec, hZv, eig_pow Z v η hZv (N - 1)]
      have e3 := vec_eq hv0 e2
      obtain ⟨M, hM1⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [hM1, Nat.add_sub_cancel] at e3
      rw [hM1] at hηN
      have hx : (η ^ c) ^ (M + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hηN, one_pow]
      have key : (η ^ c - η) * (η ^ c * η - 1) = 0 := by
        linear_combination (η ^ c * η) * e3 - η * hx + η ^ c * hηN
      rcases mul_eq_zero.1 key with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
  · have := eig_aeval Mx v (aeval η q) hMv P
    rw [hYv] at this
    exact vec_eq hv0 (by rw [zero_smul]; exact this.symm)

end PadicSections.G.LtL_MC_D
