import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
set_option autoImplicit false
noncomputable section
open Matrix Module Polynomial

namespace ArtinGaloisProofs.i2

theorem exists_eigenbasis_of_isSemisimple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : Module.End.IsSemisimple A.mulVecLin) :
    ∃ (b : Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ), ∀ i, A *ᵥ b i = d i • b i := by
  classical
  set s := A.mulVecLin with hs
  let eD := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.eigenspaces_iSupIndep s) hA.iSup_eigenspace_eq_top
  let v : Basis ((ν : ℂ) × Fin (finrank ℂ (Module.End.eigenspace s ν))) ℂ (Fin n → ℂ) :=
    eD.collectedBasis fun μ ↦ Module.finBasis ℂ (Module.End.eigenspace s μ)
  let _ : Fintype ((ν : ℂ) × Fin (finrank ℂ (Module.End.eigenspace s ν))) := FiniteDimensional.fintypeBasisIndex v
  have hsv (i : (ν : ℂ) × Fin (finrank ℂ (Module.End.eigenspace s ν))) : s (v i) = i.1 • v i :=
    Module.End.mem_eigenspace_iff.mp (eD.collectedBasis_mem _ i)
  have hc : Fintype.card ((ν : ℂ) × Fin (finrank ℂ (Module.End.eigenspace s ν))) = n := by
    rw [← Module.finrank_eq_card_basis v]; simp
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨v.reindex e, fun i => (e.symm i).1, fun i => ?_⟩
  rw [Basis.reindex_apply]
  have := hsv (e.symm i)
  exact this

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem toMatrix_diag (M : Matrix (Fin n) (Fin n) ℂ) (b : Basis ι ℂ (Fin n → ℂ)) (c : ι → ℂ)
    (h : ∀ i, M *ᵥ b i = c i • b i) : LinearMap.toMatrix b b (Matrix.toLin' M) = diagonal c := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, h, map_smul, b.repr_self, diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem eig_pow (A : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) (μ : ℂ) (h : A *ᵥ a = μ • a) (m : ℕ) :
    (A ^ m) *ᵥ a = μ ^ m • a := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem trace_eq (M : Matrix (Fin n) (Fin n) ℂ) (b : Basis ι ℂ (Fin n → ℂ)) (c : ι → ℂ)
    (h : ∀ i, M *ᵥ b i = c i • b i) : M.trace = ∑ i, c i := by
  have h1 : LinearMap.trace ℂ _ (Matrix.toLin' M) = M.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  rw [← h1, LinearMap.trace_eq_matrix_trace ℂ b, toMatrix_diag M b c h, trace_diagonal]

theorem det_eq (M : Matrix (Fin n) (Fin n) ℂ) (b : Basis ι ℂ (Fin n → ℂ)) (c : ι → ℂ)
    (h : ∀ i, M *ᵥ b i = c i • b i) : M.det = ∏ i, c i := by
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b, toMatrix_diag M b c h, det_diagonal]

theorem roots_eq (M : Matrix (Fin n) (Fin n) ℂ) (b : Basis ι ℂ (Fin n → ℂ)) (c : ι → ℂ)
    (h : ∀ i, M *ᵥ b i = c i • b i) : M.charpoly.roots = Finset.univ.val.map c := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ b, toMatrix_diag M b c h, charpoly_diagonal]
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map c), Multiset.map_map]
  rfl

theorem trace_pow (A : Matrix (Fin n) (Fin n) ℂ) (b : Basis ι ℂ (Fin n → ℂ)) (c : ι → ℂ)
    (h : ∀ i, A *ᵥ b i = c i • b i) (m : ℕ) : (A ^ m).trace = ∑ i, c i ^ m :=
  trace_eq _ b _ fun i => eig_pow A _ _ (h i) m

theorem det_one_sub (A : Matrix (Fin n) (Fin n) ℂ) (b : Basis ι ℂ (Fin n → ℂ)) (c : ι → ℂ)
    (h : ∀ i, A *ᵥ b i = c i • b i) (x : ℂ) : (1 - x • A).det = ∏ i, (1 - x * c i) :=
  det_eq _ b _ fun i => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h, smul_smul, sub_smul, one_smul]

theorem sum_pow_roots (A : Matrix (Fin n) (Fin n) ℂ) (b : Basis ι ℂ (Fin n → ℂ)) (c : ι → ℂ)
    (h : ∀ i, A *ᵥ b i = c i • b i) (m : ℕ) : (A.charpoly.roots.map (· ^ m)).sum = (A ^ m).trace := by
  rw [roots_eq A b c h, trace_pow A b c h, Multiset.map_map]
  rfl

theorem log_prod {κ : Type} [Fintype κ] (y : κ → ℂ) (hy : ∀ k, ‖y k‖ < 1) :
    HasSum (fun m : ℕ+ => ∑ k, y k ^ (m : ℕ) / (m : ℕ)) (∑ k, -Complex.log (1 - y k)) ∧
      Complex.exp (∑ k, -Complex.log (1 - y k)) * ∏ k, (1 - y k) = 1 := by
  constructor
  · refine hasSum_sum fun k _ => ?_
    have h0 := Complex.hasSum_taylorSeries_neg_log (hy k)
    have := (Function.Injective.hasSum_iff (f := fun n : ℕ => y k ^ n / n) PNat.coe_injective
      (fun n hn => by
        have : n = 0 := by
          by_contra hne
          exact hn ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
        subst this; simp)).2 h0
    exact this
  · rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    have hne : 1 - y k ≠ 0 := by
      intro h0
      have : y k = 1 := by linear_combination -h0
      have := hy k; rw [‹y k = 1›] at this; simp at this
    rw [Complex.exp_neg, Complex.exp_log hne, inv_mul_cancel₀ hne]

end ArtinGaloisProofs.i2
