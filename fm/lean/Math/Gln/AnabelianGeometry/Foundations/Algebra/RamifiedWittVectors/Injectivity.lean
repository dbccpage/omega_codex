import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Structure

namespace PadicSections.G.RamifiedWittVectors.WittMapRange

noncomputable section

open TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) {k₀ k : Type} [CommRing k₀] [CommRing k]

theorem repr_basis_ramifiedWittMap (hE : E.Monic) (f : k₀ →+* k) (x : RamifiedWittVector p E k₀) (i : Fin E.natDegree) :
    (WittTeichmullerReduction.bas p E k hE).repr (wm p E f x) i =
      WittVector.map f ((WittTeichmullerReduction.bas p E k₀ hE).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w r =>
    have : wm p E f (w ⊗ₜ[ℤ] r) = (WittVector.map f w) ⊗ₜ[ℤ] r := by
      simp [wm]
    rw [this]
    unfold WittTeichmullerReduction.bas
    erw [Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul, eq_intCast,
      map_intCast]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem mem_range_iff (hE : E.Monic) (f : k₀ →+* k) (x : RamifiedWittVector p E k) :
    x ∈ (wm p E f).range ↔ ∀ i, (WittTeichmullerReduction.bas p E k hE).repr x i ∈ Set.range (WittVector.map f) := by
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨_, (repr_basis_ramifiedWittMap p E hE f z i).symm⟩
  · intro h
    choose c hc using h
    refine ⟨(WittTeichmullerReduction.bas p E k₀ hE).equivFun.symm c, ?_⟩
    apply (WittTeichmullerReduction.bas p E k hE).repr.injective
    ext i
    rw [repr_basis_ramifiedWittMap, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, hc]

theorem inj (hE : E.Monic) (f : k₀ →+* k) (hf : Function.Injective f) :
    Function.Injective (wm p E f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (WittTeichmullerReduction.bas p E k₀ hE).repr.injective
  refine Finsupp.ext fun i => ?_
  have h := repr_basis_ramifiedWittMap p E hE f x i
  rw [hx, map_zero, Finsupp.zero_apply] at h
  rw [map_zero, Finsupp.zero_apply]
  apply WittVector.map_injective f hf
  rw [← h, map_zero]

end

end PadicSections.G.RamifiedWittVectors.WittMapRange
