import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.RationalPoint

noncomputable section

namespace PadicSections
namespace G
namespace TensorFieldsDomain

open scoped TensorProduct

theorem isDomain_tensor (k A L : Type) [Field k] [IsAlgClosed k] [Field A] [Algebra k A] [Field L]
    [Algebra k L] : IsDomain (A ⊗[k] L) := by
  classical
  let b := Module.Basis.ofVectorSpace k L
  let bT := Algebra.TensorProduct.basis A b
  have hbT : ∀ i, bT i = (1 : A) ⊗ₜ b i := fun i => Algebra.TensorProduct.basis_apply b i
  have key : ∀ x y : A ⊗[k] L, x * y = 0 → x ≠ 0 → y ≠ 0 → False := by
    intro x y hxy hx hy
    let cx := bT.repr x
    let cy := bT.repr y
    obtain ⟨i0, hi0⟩ : ∃ i, cx i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (bT.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    obtain ⟨j0, hj0⟩ : ∃ i, cy i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (bT.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    let R := Algebra.adjoin k ((cx.frange ∪ cy.frange : Finset A) : Set A)
    have : Algebra.FiniteType k R := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
    have memx : ∀ i, cx i ∈ R := fun i => by
      by_cases h : cx i = 0
      · rw [h]; exact zero_mem _
      · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _
          (Finsupp.mem_frange.2 ⟨h, i, rfl⟩)))
    have memy : ∀ i, cy i ∈ R := fun i => by
      by_cases h : cy i = 0
      · rw [h]; exact zero_mem _
      · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finsupp.mem_frange.2 ⟨h, i, rfl⟩)))
    let x' : R ⊗[k] L := ∑ i ∈ cx.support, (⟨cx i, memx i⟩ : R) ⊗ₜ b i
    let y' : R ⊗[k] L := ∑ i ∈ cy.support, (⟨cy i, memy i⟩ : R) ⊗ₜ b i
    let ι : R ⊗[k] L →ₐ[k] A ⊗[k] L := Algebra.TensorProduct.map R.val (AlgHom.id k L)
    have hrep : ∀ z : A ⊗[k] L, ∑ i ∈ (bT.repr z).support, (bT.repr z i) ⊗ₜ[k] b i = z := by
      intro z
      conv_rhs => rw [← bT.linearCombination_repr z]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbT, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hιx : ι x' = x := by
      simp only [x', map_sum, ι, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact hrep x
    have hιy : ι y' = y := by
      simp only [y', map_sum, ι, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact hrep y
    have hιinj : Function.Injective ι := by
      have h1 : (ι : R ⊗[k] L → A ⊗[k] L) = LinearMap.rTensor L R.val.toLinearMap := by
        funext z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a c => simp [ι]
        | add u v hu hv => rw [map_add, map_add, hu, hv]
      rw [h1]
      exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
    have h0 : x' * y' = 0 := hιinj (by rw [map_mul, hιx, hιy, hxy, map_zero])
    let r : R := ⟨cx i0, memx i0⟩ * ⟨cy j0, memy j0⟩
    have hr : ¬ IsNilpotent r := by
      intro h
      have : r = 0 := h.eq_zero
      apply mul_ne_zero hi0 hj0
      exact congrArg Subtype.val this
    obtain ⟨φ, hφ⟩ := NonNilpotentPoint.exists_point k R r hr
    have hφx : φ ⟨cx i0, memx i0⟩ ≠ 0 := fun h => hφ (by
      show φ ((⟨cx i0, memx i0⟩ : R) * ⟨cy j0, memy j0⟩) = 0
      rw [map_mul, h, zero_mul])
    have hφy : φ ⟨cy j0, memy j0⟩ ≠ 0 := fun h => hφ (by
      show φ ((⟨cx i0, memx i0⟩ : R) * ⟨cy j0, memy j0⟩) = 0
      rw [map_mul, h, mul_zero])
    let Ψ : R ⊗[k] L →ₐ[k] L :=
      Algebra.TensorProduct.lift ((Algebra.ofId k L).comp φ) (AlgHom.id k L) (fun _ _ => Commute.all _ _)
    have hx'ne : Ψ x' ≠ 0 := by
      intro h
      have h' : ∑ i ∈ cx.support, φ ⟨cx i, memx i⟩ • b i = 0 := by
        rw [← h]; simp [x', Ψ, map_sum, Algebra.smul_def]
      exact hφx (linearIndependent_iff'.1 b.linearIndependent _ (fun i => φ ⟨cx i, memx i⟩) h' i0
        (Finsupp.mem_support_iff.2 hi0))
    have hy'ne : Ψ y' ≠ 0 := by
      intro h
      have h' : ∑ i ∈ cy.support, φ ⟨cy i, memy i⟩ • b i = 0 := by
        rw [← h]; simp [y', Ψ, map_sum, Algebra.smul_def]
      exact hφy (linearIndependent_iff'.1 b.linearIndependent _ (fun i => φ ⟨cy i, memy i⟩) h' j0
        (Finsupp.mem_support_iff.2 hj0))
    exact mul_ne_zero hx'ne hy'ne (by rw [← map_mul, h0, map_zero])
  obtain ⟨i⟩ := b.index_nonempty
  have : Nontrivial (A ⊗[k] L) := nontrivial_of_ne (bT i) 0 (bT.ne_zero i)
  have : NoZeroDivisors (A ⊗[k] L) := ⟨fun {x y} h => by
    by_contra hc
    push Not at hc
    exact key x y h hc.1 hc.2⟩
  exact NoZeroDivisors.to_isDomain _

end TensorFieldsDomain
end G
end PadicSections
