import Mathlib
import Gln.ForMathlib.Combinatorics.Relabelling
import Gln.ForMathlib.LinearAlgebra.UnitaryFactors.Gram

namespace Science.StarAlgebras
open Matrix Polynomial
open scoped ComplexOrder

variable {m n k ι κ : Type*}

theorem exists_spectral {𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) : ∃ U : Matrix n n 𝕜, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      X = U * diagonal (fun i => (hX.eigenvalues i : 𝕜)) * Uᴴ :=
  ⟨hX.eigenvectorUnitary, mem_unitaryGroup_iff.1 hX.eigenvectorUnitary.2,
    mem_unitaryGroup_iff'.1 hX.eigenvectorUnitary.2, hX.spectral_theorem⟩

theorem roots_prod_X_sub_C' [Fintype ι] (x : ι → ℂ) :
    (∏ i, (X - C (x i))).roots = Finset.univ.val.map x := by
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map x), Multiset.map_map]; rfl

theorem exists_equiv_of_prod_eq [Fintype ι] [Fintype κ] {x : ι → ℂ} {y : κ → ℂ}
    (h : ∏ i, (X - C (x i)) = ∏ j, (X - C (y j))) : ∃ e : ι ≃ κ, ∀ i, y (e i) = x i :=
  TreeHopfAlgebras.exists_equiv_of_map_univ_eq (by rw [← roots_prod_X_sub_C', h, roots_prod_X_sub_C'])

theorem sum_eigenvalues_eq [Fintype n] [DecidableEq n] {X U : Matrix n n ℂ} (hX : X.IsHermitian)
    (hU : Uᴴ * U = 1) {x : n → ℝ} (h : X = U * diagonal (fun i => (x i : ℂ)) * Uᴴ) (f : ℝ → ℝ) :
    ∑ i, f (hX.eigenvalues i) = ∑ i, f (x i) := by
  have := congrArg charpoly h
  rw [hX.charpoly_eq, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, charpoly_diagonal] at this
  obtain ⟨e, he⟩ := exists_equiv_of_prod_eq this.symm
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg f (Complex.ofReal_injective (he i))

theorem sum_eigenvalues [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∑ i, hX.eigenvalues i = X.trace.re := by
  rw [hX.trace_eq_sum_eigenvalues]; simp

theorem sum_eigenvalues_comm [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {M : Matrix m n ℂ}
    {N : Matrix n m ℂ} (h : (M * N).IsHermitian) (h' : (N * M).IsHermitian) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ i, f (h.eigenvalues i) = ∑ i, f (h'.eigenvalues i) := by
  have e := congrArg (fun p : ℂ[X] => (p.roots.map fun z => f z.re).sum) (charpoly_mul_comm' M N)
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    h.roots_charpoly_eq_eigenvalues, h'.roots_charpoly_eq_eigenvalues] at e
  simp only [roots_pow, roots_X, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, hf, smul_zero, zero_add,
    Multiset.map_map] at e
  exact e

theorem normSq_mem_doublyStochastic [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} (h : W * Wᴴ = 1) :
    (of fun i j => ‖W i j‖ ^ 2) ∈ doublyStochastic ℝ n := by
  have h' : Wᴴ * W = 1 := mul_eq_one_comm.1 h
  refine mem_doublyStochastic_iff_sum.2 ⟨fun i j => by simp, fun i => ?_, fun j => ?_⟩
  · have := congrArg Complex.re (congrFun (congrFun h i) i)
    simpa [mul_apply, Complex.mul_conj', ← Complex.ofReal_pow] using this
  · have := congrArg Complex.re (congrFun (congrFun h' j) j)
    simpa [mul_apply, Complex.conj_mul', ← Complex.ofReal_pow] using this

theorem conj_diagonal_apply [Fintype n] [DecidableEq n] (W : Matrix m n ℂ) (x : n → ℝ) (i : m) :
    (W * diagonal (fun j => (x j : ℂ)) * Wᴴ) i i = (∑ j, ‖W i j‖ ^ 2 * x j : ℝ) := by
  rw [mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply, ← Complex.mul_conj']; simp; ring

theorem exists_unitary_of_mul_conjTranspose_eq [Fintype m] [Fintype n] [DecidableEq n] {A B : Matrix m n ℂ}
    (h : A * Aᴴ = B * Bᴴ) : ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ A * U = B := by
  obtain ⟨W, hW, e⟩ := UnitaryFactors.exists_unitary_mul_of_gram_eq (X := Aᴴ) (Y := Bᴴ) (by simpa using h)
  exact ⟨Wᴴ, by rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff'.1 hW,
    by simpa using congrArg conjTranspose e.symm⟩

theorem exists_coisometry [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] {A : Matrix m n ℂ}
    {B : Matrix m k ℂ} (h : A * Aᴴ = B * Bᴴ) (hc : Fintype.card n ≤ Fintype.card k) :
    ∃ W : Matrix n k ℂ, W * Wᴴ = 1 ∧ A * W = B := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let E : Matrix n k ℂ := (1 : Matrix k k ℂ).submatrix e id
  have hE : E * Eᴴ = 1 := by
    ext i j; simp [E, mul_apply, one_apply, eq_comm]
  obtain ⟨U, hU, hB⟩ := exists_unitary_of_mul_conjTranspose_eq (A := A * E) (B := B) (by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE, Matrix.one_mul, h])
  refine ⟨E * U, ?_, by rw [← Matrix.mul_assoc, hB]⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul, hE]

theorem exists_fullRank [Fintype n] {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    ∃ (r : ℕ) (W : Matrix n (Fin r) ℂ) (L : Matrix (Fin r) n ℂ), P = W * Wᴴ ∧ L * W = 1 := by
  classical
  obtain ⟨U, -, h2, e⟩ := exists_spectral hP.isHermitian
  set x := hP.isHermitian.eigenvalues
  have hx (i) : 0 ≤ x i := hP.eigenvalues_nonneg i
  let s := (Fintype.equivFin {i // x i ≠ 0}).symm
  refine ⟨_, of fun i j => U i (s j) * √(x (s j)), of fun j i => star (U i (s j)) / √(x (s j)), ?_, ?_⟩
  · ext i j
    rw [e, mul_apply, mul_apply]
    simp only [of_apply, conjTranspose_apply, mul_diagonal]
    rw [s.sum_comp fun a : {i // x i ≠ 0} => U i a * √(x a) * star (U j a * √(x a)),
      ← Finset.sum_subtype (Finset.univ.filter (x · ≠ 0)) (by simp)
        fun a => U i a * √(x a) * star (U j a * √(x a)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (√(x a) : ℂ) * √(x a) = x a := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hx a)]
    split_ifs with h
    · simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
      linear_combination (-(U i a * (starRingEnd ℂ) (U j a))) * this
    · simp [not_not.1 h]
  · ext i j
    have := congrFun (congrFun h2 (s i)) (s j)
    simp only [mul_apply, of_apply, conjTranspose_apply] at this ⊢
    have hs : (√(x (s i)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (hx _) (s i).2.symm)).ne'
    calc _ = (∑ l, star (U l (s i)) * U l (s j)) * (√(x (s j)) / √(x (s i))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [this]
          by_cases hij : i = j
          · subst hij; simp [hs]
          · simp [hij, one_apply, Subtype.ext_iff.symm]

end Science.StarAlgebras
