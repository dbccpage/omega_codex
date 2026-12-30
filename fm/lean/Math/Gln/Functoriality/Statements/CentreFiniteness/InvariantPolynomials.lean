import Gln.Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
namespace I
open AutomorphicRepresentation
variable {T : Type} {n : ℕ}
def res : MvPolynomial (MatrixTupleIndex T n) ℂ →ₐ[ℂ] MvPolynomial (T × Fin n) ℂ :=
  aeval fun i => if i.2.1 = i.2.2 then X (i.1, i.2.1) else 0
theorem matrixEval_add (p q : MvPolynomial (MatrixTupleIndex T n) ℂ) (ξ) : evalMatrixTuple (p + q) ξ = evalMatrixTuple p ξ + evalMatrixTuple q ξ := by simp [evalMatrixTuple]
theorem matrixEval_mul (p q : MvPolynomial (MatrixTupleIndex T n) ℂ) (ξ) : evalMatrixTuple (p * q) ξ = evalMatrixTuple p ξ * evalMatrixTuple q ξ := by simp [evalMatrixTuple]
theorem evalMatrices_C (c : ℂ) (ξ : T → Matrix (Fin n) (Fin n) ℂ) : evalMatrixTuple (C c : MvPolynomial (MatrixTupleIndex T n) ℂ) ξ = c := by simp [evalMatrixTuple]
theorem evalMatrices_X (i : MatrixTupleIndex T n) (ξ : T → Matrix (Fin n) (Fin n) ℂ) : evalMatrixTuple (X i) ξ = ξ i.1 i.2.1 i.2.2 := by simp [evalMatrixTuple]
theorem eval_res (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (x : T × Fin n → ℂ) :
    eval x (res p) = evalMatrixTuple p (fun τ => diagonal fun a => x (τ, a)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [res, evalMatrixTuple]
  | add p q hp hq => rw [map_add, map_add, hp, hq, matrixEval_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, matrixEval_mul, evalMatrices_X]
    congr 1
    obtain ⟨τ, a, b⟩ := i
    by_cases h : a = b
    · subst h; simp [res]
    · simp [res, h]
def Inv (T : Type) (n : ℕ) : Subalgebra ℂ (MvPolynomial (MatrixTupleIndex T n) ℂ) where
  carrier := {p | ∀ g, InvAt p g}
  mul_mem' := fun {p q} hp hq g ξ => by rw [matrixEval_mul, matrixEval_mul, hp g ξ, hq g ξ]
  add_mem' := fun {p q} hp hq g ξ => by rw [matrixEval_add, matrixEval_add, hp g ξ, hq g ξ]
  algebraMap_mem' := fun c g ξ => by
    show evalMatrixTuple (C c) _ = evalMatrixTuple (C c) _
    rw [evalMatrices_C, evalMatrices_C]
def HermitianTuples (T : Type) (n : ℕ) : Submodule ℝ (MatrixTupleIndex T n → ℂ) where
  carrier := {x | ∀ τ a b, x (τ, b, a) = (starRingEnd ℂ) (x (τ, a, b))}
  add_mem' := fun {x y} hx hy τ a b => by simp [hx τ a b, hy τ a b]
  zero_mem' := fun τ a b => by simp
  smul_mem' := fun c x hx τ a b => by simp [hx τ a b]
theorem span_hermitianTuples_eq_top : Submodule.span ℂ (HermitianTuples T n : Set (MatrixTupleIndex T n → ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let y : MatrixTupleIndex T n → ℂ := fun i => (x i + (starRingEnd ℂ) (x (i.1, i.2.2, i.2.1))) / 2
  let z : MatrixTupleIndex T n → ℂ := fun i => (-Complex.I / 2) * (x i - (starRingEnd ℂ) (x (i.1, i.2.2, i.2.1)))
  have hy : y ∈ HermitianTuples T n := fun τ a b => by
    simp only [y, map_div₀, map_add, Complex.conj_conj, map_ofNat]
    ring
  have hz : z ∈ HermitianTuples T n := fun τ a b => by
    simp only [z, map_div₀, map_mul, map_neg, map_sub, Complex.conj_conj, Complex.conj_I, map_ofNat]
    ring
  have hx : x = y + Complex.I • z := by
    funext i
    simp only [y, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((x i - (starRingEnd ℂ) (x (i.1, i.2.2, i.2.1))) / 2) * this
  rw [hx]
  exact Submodule.add_mem _ (Submodule.subset_span hy) (Submodule.smul_mem _ _ (Submodule.subset_span hz))
def uu (U : Matrix.unitaryGroup (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨U.1, star U.1, Matrix.mem_unitaryGroup_iff.1 U.2, Matrix.mem_unitaryGroup_iff'.1 U.2⟩
theorem herm_conj {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A = (uu hA.eigenvectorUnitary).val * diagonal (fun a => (hA.eigenvalues a : ℂ)) *
      (uu hA.eigenvectorUnitary)⁻¹.val := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h
theorem inj_res [Fintype T] (hRF : RealFormZariskiDense) {p : MvPolynomial (MatrixTupleIndex T n) ℂ} (hp : ∀ g, InvAt p g) (h0 : res p = 0) : p = 0 := by
  refine hRF (MatrixTupleIndex T n) (HermitianTuples T n) span_hermitianTuples_eq_top p fun x hx => ?_
  have hA : ∀ τ, (Matrix.of fun a b => x (τ, a, b)).IsHermitian := fun τ =>
    Matrix.IsHermitian.ext fun a b => (by
      have := hx τ b a
      simp only [Matrix.of_apply]
      rw [this]
      simp)
  have h1 : eval x p = evalMatrixTuple p (fun τ => Matrix.of fun a b => x (τ, a, b)) := rfl
  have h2 : (fun τ => Matrix.of fun a b => x (τ, a, b)) = fun τ =>
      (uu (hA τ).eigenvectorUnitary).val * diagonal (fun a => ((hA τ).eigenvalues a : ℂ)) *
      (uu (hA τ).eigenvectorUnitary)⁻¹.val := funext fun τ => herm_conj (hA τ)
  rw [h1, h2, hp (fun τ => uu (hA τ).eigenvectorUnitary)]
  have h3 := eval_res p (fun i => ((hA i.1).eigenvalues i.2 : ℂ))
  rw [h0, map_zero] at h3
  exact h3.symm
theorem pm (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) :
    (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id * M = M.submatrix σ id := by
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply]
theorem mp (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ) :
    M * (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ.symm id = M.submatrix id σ := by
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
def pu (σ : Equiv.Perm (Fin n)) : GL (Fin n) ℂ :=
  ⟨(1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id, (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ.symm id,
    by rw [pm]; ext a b; simp [Matrix.one_apply], by rw [pm]; ext a b; simp [Matrix.one_apply]⟩
theorem perm_conj_diagonal₂ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) :
    (pu σ).val * diagonal d * (pu σ)⁻¹.val = diagonal (fun a => d (σ a)) := by
  show (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id * diagonal d * (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ.symm id = _
  rw [pm, mp]
  ext a b
  simp [diagonal_apply]
theorem sym_res {p : MvPolynomial (MatrixTupleIndex T n) ℂ} (hp : ∀ g, InvAt p g) (σ : T → Equiv.Perm (Fin n)) :
    rename (fun i : T × Fin n => (i.1, σ i.1 i.2)) (res p) = res p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_rename, eval_res, eval_res, ← hp (fun τ => pu (σ τ)) (fun τ => diagonal fun a => x (τ, a))]
  congr 1
  funext τ
  rw [perm_conj_diagonal₂]
  rfl
theorem evalMatrices_charpolyCoeff (τ : T) (k : ℕ) (ξ : T → Matrix (Fin n) (Fin n) ℂ) :
    evalMatrixTuple (chp n τ k) ξ = (-(ξ τ)).charpoly.coeff (n - k) := by
  unfold evalMatrixTuple chp
  rw [← Polynomial.coeff_map (f := eval fun i : MatrixTupleIndex T n => ξ i.1 i.2.1 i.2.2), ← Matrix.charpoly_map]
  refine congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.coeff (n - k)) ?_
  ext a b
  simp
theorem charpolyCoeff_mem_invariants (τ : T) (k : ℕ) : chp n τ k ∈ Inv T n := fun g ξ => by
  rw [evalMatrices_charpolyCoeff, evalMatrices_charpolyCoeff]
  have : -((g τ).val * ξ τ * (g τ)⁻¹.val) = (g τ).val * (-ξ τ) * ((g τ).val)⁻¹ := by
    rw [Matrix.coe_units_inv]; simp
  rw [this, Matrix.charpoly_units_conj]
theorem restrict_charpolyCoeff_eq_esymm (τ : T) {k : ℕ} (hk : k ≤ n) : res (chp n τ k) = rename (Prod.mk τ) (esymm (Fin n) ℂ k) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_res, evalMatrices_charpolyCoeff, eval_rename]
  have h1 : (-(diagonal fun a => x (τ, a))).charpoly =
      ∏ a ∈ (Finset.univ : Finset (Fin n)), (Polynomial.X + Polynomial.C (x (τ, a))) := by
    rw [Matrix.diagonal_neg, Matrix.charpoly_diagonal]
    simp
  rw [h1, Finset.prod_X_add_C_coeff _ _ (by simp)]
  simp [MvPolynomial.esymm, map_sum, map_prod, Nat.sub_sub_self hk]
theorem supMul {S : ℕ → Submodule ℂ (MvPolynomial (MatrixTupleIndex T n) ℂ)}
    (hm : ∀ i j, ∀ p ∈ S i, ∀ q ∈ S j, p * q ∈ S (i + j)) {p q : MvPolynomial (MatrixTupleIndex T n) ℂ}
    (hp : p ∈ ⨆ d, S d) (hq : q ∈ ⨆ d, S d) : p * q ∈ ⨆ d, S d := by
  induction hp using Submodule.iSup_induction' with
  | mem i p hp =>
    induction hq using Submodule.iSup_induction' with
    | mem j q hq => exact Submodule.mem_iSup_of_mem (i + j) (hm i j p hp q hq)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
theorem comp_mem {S : ℕ → Submodule ℂ (MvPolynomial (MatrixTupleIndex T n) ℂ)} (hh : ∀ d, ∀ p ∈ S d, p.IsHomogeneous d)
    (d : ℕ) {r : MvPolynomial (MatrixTupleIndex T n) ℂ} (hr : r ∈ ⨆ d, S d) : homogeneousComponent d r ∈ S d := by
  induction hr using Submodule.iSup_induction' with
  | mem e r hr =>
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hh e r hr))]
    split_ifs with h
    · subst h; exact hr
    · exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
theorem adj_sup {S : ℕ → Submodule ℂ (MvPolynomial (MatrixTupleIndex T n) ℂ)} (h1 : 1 ∈ S 0)
    (hm : ∀ i j, ∀ p ∈ S i, ∀ q ∈ S j, p * q ∈ S (i + j)) (hc : ∀ τ k, k ≤ n → chp n τ k ∈ S k)
    {q : MvPolynomial (MatrixTupleIndex T n) ℂ} (hq : q ∈ Algebra.adjoin ℂ {q | ∃ τ k, k ≤ n ∧ q = chp n τ k}) : q ∈ ⨆ d, S d := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨τ, k, hk, rfl⟩ := hx
    exact Submodule.mem_iSup_of_mem k (hc τ k hk)
  | algebraMap c =>
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ h1
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact supMul hm hx hy
end I
open I in
theorem z1 : Z1 := by
  intro hRF hZa T _ n S h1 hm hh hc d p hp hi
  have h2 := hZa T n (res p) (sym_res hi)
  have h3 : {q | ∃ τ k, k ≤ n ∧ q = rename (Prod.mk τ) (esymm (Fin n) ℂ k)} =
      (res : MvPolynomial (MatrixTupleIndex T n) ℂ →ₐ[ℂ] _) '' {q | ∃ τ k, k ≤ n ∧ q = chp n τ k} := by
    ext q
    constructor
    · rintro ⟨τ, k, hk, rfl⟩
      exact ⟨_, ⟨τ, k, hk, rfl⟩, restrict_charpolyCoeff_eq_esymm τ hk⟩
    · rintro ⟨_, ⟨τ, k, hk, rfl⟩, rfl⟩
      exact ⟨τ, k, hk, restrict_charpolyCoeff_eq_esymm τ hk⟩
  rw [h3, ← AlgHom.map_adjoin] at h2
  obtain ⟨q, hq, hqe⟩ := Subalgebra.mem_map.1 h2
  have h4 : Algebra.adjoin ℂ {q | ∃ τ k, k ≤ n ∧ q = chp n τ k} ≤ Inv T n :=
    Algebra.adjoin_le (by rintro _ ⟨τ, k, hk, rfl⟩; exact charpolyCoeff_mem_invariants τ k)
  have h5 : p - q = 0 := by
    refine inj_res hRF (n := n) (T := T) (fun g => (Inv T n).sub_mem (show p ∈ Inv T n from hi) (h4 hq) g) ?_
    rw [map_sub, hqe, sub_self]
  have h6 : p = q := sub_eq_zero.1 h5
  have h7 : q ∈ ⨆ d, S d := adj_sup h1 hm hc hq
  have h8 := comp_mem hh d (h6 ▸ h7)
  rwa [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hp), if_pos rfl] at h8
end AutomorphicRepComparison.Z
