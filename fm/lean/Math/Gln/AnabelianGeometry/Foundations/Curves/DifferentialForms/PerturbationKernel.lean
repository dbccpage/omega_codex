import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.PolynomialMatrixKernel

noncomputable section
namespace PadicSections
namespace G
open Polynomial Matrix

theorem exists_series_kernel_of_infinite_kernel {k V Q : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup Q] [Module k Q] (N : ℕ) (T : ℕ → V →ₗ[k] Q) (hT : ∀ j, N ≤ j → T j = 0)
    (hS : {a : k | ∃ v : V, v ≠ 0 ∧ ∑ j ∈ Finset.range N, a ^ j • T j v = 0}.Infinite) :
    ∃ w : ℕ → V, w 0 ≠ 0 ∧ ∀ s, ∑ j ∈ Finset.range (s + 1), T j (w (s - j)) = 0 := by
  classical
  let n := Module.finrank k V
  let b : Module.Basis (Fin n) k V := Module.finBasis k V
  let W : Submodule k Q := Submodule.span k (Set.range fun p : Fin N × Fin n => T p.1 (b p.2))
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hmem : ∀ j v, T j v ∈ W := by
    intro j v
    by_cases hj : N ≤ j
    · rw [hT j hj]
      exact W.zero_mem
    · push Not at hj
      rw [← b.sum_repr v, map_sum]
      refine W.sum_mem fun i _ => ?_
      rw [map_smul]
      exact W.smul_mem _ (Submodule.subset_span ⟨(⟨j, hj⟩, i), rfl⟩)
  let T' : ℕ → V →ₗ[k] W := fun j => (T j).codRestrict W (hmem j)
  have hT' : ∀ j v, ((T' j v : W) : Q) = T j v := fun _ _ => rfl
  let m := Module.finrank k W
  let c : Module.Basis (Fin m) k W := Module.finBasis k W
  let A : ℕ → Fin n → Fin m → k := fun j i r => c.repr (T' j (b i)) r
  have hA : ∀ j, N ≤ j → ∀ i r, A j i r = 0 := by
    intro j hj i r
    have h0 : T' j (b i) = 0 := Subtype.ext (by rw [hT', hT j hj]; rfl)
    simp only [A, h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  let M : Matrix (Fin m) (Fin n) k[X] := fun r i => ∑ j ∈ Finset.range N, C (A j i r) * X ^ j
  have hrepr : ∀ (y : ℕ → Fin n → k) (J : Finset ℕ) r,
      c.repr (∑ j ∈ J, T' j (∑ i, y j i • b i)) r = ∑ j ∈ J, ∑ i, y j i * A j i r := by
    intro y J r
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, A]
  have heval : ∀ (a : k) (x : Fin n → k) r, ((M.map (evalRingHom a)) *ᵥ x) r =
      ∑ j ∈ Finset.range N, ∑ i, (a ^ j * x i) * A j i r := by
    intro a x r
    have hM : ∀ i, (M.map (evalRingHom a)) r i = ∑ j ∈ Finset.range N, A j i r * a ^ j := by
      intro i
      rw [Matrix.map_apply]
      simp [M, eval_finsetSum]
    simp only [Matrix.mulVec, dotProduct, hM, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hS' : {a : k | ∃ v : Fin n → k, v ≠ 0 ∧ (M.map (evalRingHom a)) *ᵥ v = 0}.Infinite := by
    apply hS.mono
    rintro a ⟨v, hv, hsum⟩
    refine ⟨fun i => b.repr v i, ?_, ?_⟩
    · intro h
      apply hv
      rw [← b.sum_repr v]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show b.repr v i = 0 from congrFun h i, zero_smul]
    · funext r
      rw [heval, Pi.zero_apply]
      have h1 : (∑ j ∈ Finset.range N, T' j (∑ i, (a ^ j * b.repr v i) • b i)) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero, ← hsum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT']
        have e : ∑ i, (a ^ j * b.repr v i) • b i = a ^ j • v := by
          conv_rhs => rw [← b.sum_repr v]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
        rw [e, map_smul]
      have h2 := congrArg (fun z => c.repr z r) h1
      have h3 := hrepr (fun j i => a ^ j * b.repr v i) (Finset.range N) r
      rw [h3, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
      exact h2
  obtain ⟨w', ⟨i0, hi0⟩, hMw⟩ := exists_polynomial_kernel_of_infinite_eval_kernel M hS'
  refine ⟨fun s => ∑ i, (w' i).coeff s • b i, ?_, ?_⟩
  · intro h
    exact hi0 ((Fintype.linearIndependent_iff.1 b.linearIndependent) (fun i => (w' i).coeff 0) h i0)
  · intro s
    have hcoef : ∀ (a : k) (j : ℕ) (p : k[X]),
        (C a * X ^ j * p).coeff s = if j ≤ s then a * p.coeff (s - j) else 0 := by
      intro a j p
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      split_ifs <;> simp
    have hW : ∑ j ∈ Finset.range (s + 1), T' j (∑ i, (w' i).coeff (s - j) • b i) = 0 := by
      apply c.repr.injective
      rw [map_zero]
      ext r
      have h4 := hrepr (fun j i => (w' i).coeff (s - j)) (Finset.range (s + 1)) r
      rw [h4, Finsupp.coe_zero, Pi.zero_apply]
      have h3 := congrArg (fun p => Polynomial.coeff p s) (congrFun hMw r)
      simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply, coeff_zero, Finset.sum_mul,
        finset_sum_coeff] at h3
      let G : ℕ → k := fun j => ∑ i, if j ≤ s then A j i r * (w' i).coeff (s - j) else 0
      have e1 : ∑ j ∈ Finset.range (s + 1), ∑ i, (w' i).coeff (s - j) * A j i r =
          ∑ j ∈ Finset.range (N + s + 1), G j := by
        rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : s + 1 ≤ N + s + 1))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjs : j ≤ s := by rw [Finset.mem_range] at hj; omega
          simp only [G, if_pos hjs, mul_comm]
        · intro j _ hj
          have hjs : ¬ j ≤ s := by rw [Finset.mem_range] at hj; omega
          simp only [G, if_neg hjs, Finset.sum_const_zero]
      have e2 : ∑ i, ∑ j ∈ Finset.range N, (C (A j i r) * X ^ j * w' i).coeff s =
          ∑ j ∈ Finset.range (N + s + 1), G j := by
        rw [Finset.sum_comm, ← Finset.sum_subset (Finset.range_subset_range.2 (by omega : N ≤ N + s + 1))]
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hcoef _ _ _
        · intro j _ hj
          have hjN : N ≤ j := by rw [Finset.mem_range] at hj; omega
          simp only [G, hA j hjN, zero_mul, ite_self, Finset.sum_const_zero]
      rw [e1, ← e2]
      exact h3
    have h5 := congrArg Subtype.val hW
    rw [Submodule.coe_sum, Submodule.coe_zero] at h5
    simpa only [hT'] using h5

end G
end PadicSections
