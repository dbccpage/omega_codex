import Mathlib

namespace PadicSections
namespace G
namespace ExteriorPowerRoots

open Set.powersetCard Polynomial

variable {F : Type} [Field F] {k n : ℕ}

noncomputable def MinorsMatrix (T : Matrix (Fin k) (Fin k) F) : Matrix (Set.powersetCard (Fin k) n) (Set.powersetCard (Fin k) n) F :=
  fun s t => (Matrix.of fun i j => T (ofFinEmbEquiv.symm s j) (ofFinEmbEquiv.symm t i)).det

noncomputable def code (s : Set.powersetCard (Fin k) n) : ℕ := ∑ a ∈ (s : Finset (Fin k)), 2 ^ (a : ℕ)

theorem code_eq (s : Set.powersetCard (Fin k) n) : code s = ∑ i : Fin n, 2 ^ ((ofFinEmbEquiv.symm s i : Fin k) : ℕ) := by
  rw [code, ofFinEmbEquiv_symm_apply]
  rw [← Finset.sum_coe_sort]
  exact (Fintype.sum_equiv ((s : Finset (Fin k)).orderIsoOfFin s.prop).toEquiv _ _ (fun i => rfl)).symm

theorem code_inj : Function.Injective (code (k := k) (n := n)) := by
  intro s t h
  have h2 : ∑ a ∈ (s : Finset (Fin k)).map Fin.valEmbedding, 2 ^ a = ∑ a ∈ (t : Finset (Fin k)).map Fin.valEmbedding, 2 ^ a := by
    simpa [code] using h
  have h3 := Finset.geomSum_injective (n := 2) rfl.le h2
  apply Subtype.ext
  exact Finset.map_injective _ h3

variable (T : Matrix (Fin k) (Fin k) F) (hT : ∀ a b, b < a → T a b = 0)
include hT

theorem minorMatrix_eq_zero_of_code_lt (s t : Set.powersetCard (Fin k) n) (h : code t < code s) : MinorsMatrix T s t = 0 := by
  by_contra hne
  rw [MinorsMatrix, Matrix.det_apply] at hne
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hp : ∏ i, T (ofFinEmbEquiv.symm s i) (ofFinEmbEquiv.symm t (σ i)) ≠ 0 := by
    intro h0
    apply hσ
    simp only [Matrix.of_apply]
    rw [h0, smul_zero]
  have hle : ∀ i, ofFinEmbEquiv.symm s i ≤ ofFinEmbEquiv.symm t (σ i) := by
    intro i
    by_contra hlt
    exact (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ _) (hT _ _ (lt_of_not_ge hlt))
  have : code s ≤ code t := by
    rw [code_eq, code_eq, ← Equiv.sum_comp σ (fun i => 2 ^ ((ofFinEmbEquiv.symm t i : Fin k) : ℕ))]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.pow_le_pow_right (by norm_num) (hle i)
  omega

theorem Nm_diagonal_eq_prod (s : Set.powersetCard (Fin k) n) : MinorsMatrix T s s = ∏ i, T (ofFinEmbEquiv.symm s i) (ofFinEmbEquiv.symm s i) := by
  rw [MinorsMatrix, Matrix.det_of_isLowerTriangular]
  · rfl
  · intro i j h
    simp only [Matrix.of_apply]
    apply hT
    exact (ofFinEmbEquiv.symm s).strictMono (OrderDual.toDual_lt_toDual.mp h)

omit hT in
theorem roots_prod_sub {ι : Type} [Fintype ι] (g : ι → F) : (∏ i, (X - C (g i))).roots = Finset.univ.val.map g := by
  rw [Finset.prod_eq_multiset_prod]
  have h : Finset.univ.val.map (fun i => X - C (g i)) = (Finset.univ.val.map g).map (fun a => X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [h, roots_multiset_prod_X_sub_C]

theorem roots_charpoly_minorMatrix : (MinorsMatrix (n := n) T).charpoly.roots = Finset.univ.val.map (fun s : Set.powersetCard (Fin k) n => ∏ i, T (ofFinEmbEquiv.symm s i) (ofFinEmbEquiv.symm s i)) := by
  let e := Equiv.ofInjective (code (k := k) (n := n)) code_inj
  have hc : ∀ x, code (e.symm x) = (x : ℕ) := by
    intro x
    have := congrArg Subtype.val (e.apply_symm_apply x)
    rw [Equiv.ofInjective_apply] at this
    exact this
  have hU : (Matrix.reindex e e (MinorsMatrix (n := n) T)).IsUpperTriangular := by
    intro x y h
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    apply minorMatrix_eq_zero_of_code_lt T hT
    rw [hc, hc]
    exact h
  rw [← Matrix.charpoly_reindex e, Matrix.charpoly_of_isUpperTriangular _ hU, roots_prod_sub,
    ← Multiset.map_univ_val_equiv e, Multiset.map_map]
  congr 1
  funext s
  simp only [Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact Nm_diagonal_eq_prod T hT s

end ExteriorPowerRoots
end G
end PadicSections
