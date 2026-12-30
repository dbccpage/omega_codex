import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.entLocA
open Polynomial

theorem det_one_sub_smul {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (c : ℂ) :
    LinearMap.det (1 - c • f) = (f.charpoly.roots.map fun l => 1 - l * c).prod := by
  have hs : f.charpoly.Splits := IsAlgClosed.splits _
  have hcard : f.charpoly.roots.card = Module.finrank ℂ V := by
    rw [← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h1 : (1 : Module.End ℂ V) - c • f = c • (algebraMap ℂ _ c⁻¹ - f) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly, hs.eval_eq_prod_roots,
      (LinearMap.charpoly_monic f).leadingCoeff, one_mul, ← hcard]
    have h2 : c ^ f.charpoly.roots.card = (f.charpoly.roots.map fun _ => c).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate]
    rw [h2, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun l _ => ?_
    field_simp

theorem roots_eig {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (l : ℂ) (hl : l ∈ f.charpoly.roots) : ∃ y : V, y ≠ 0 ∧ f y = l • y := by
  have h : f.HasEigenvalue l :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly f l).2 (Polynomial.isRoot_of_mem_roots hl)
  obtain ⟨y, hy⟩ := h.exists_hasEigenvector
  exact ⟨y, hy.2, hy.apply_eq_smul⟩

theorem roots_card {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) : f.charpoly.roots.card = Module.finrank ℂ V := by
  rw [← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

end ArtinGaloisProofs.entLocA
