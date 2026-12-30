import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part21

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Topology

section
variable {I : Type}

def NormalFormGenerators (i0 k0 : I) (ν : C(M I, PlaneConfiguration I)) : Set C(M I, ℂ) :=
  {f | (∃ i, f = NormalFormFreeCoord i0 k0 ν i) ∨
    ∃ j, ∀ x, f x * MvPolynomial.eval (fun i => NormalFormFreeCoord i0 k0 ν i x) (NormalFormDifferencePoly i0 k0 j) = 1}

def NormalFormCoord (ν : C(M I, PlaneConfiguration I)) (i : I) : C(M I, ℂ) :=
  ⟨fun x => (ν x).1 i, (continuous_apply i).comp (continuous_subtype_val.comp ν.continuous)⟩

def NormalFormInvDifference (ν : C(M I, PlaneConfiguration I)) (p : {p : I × I // p.1 ≠ p.2}) : C(M I, ℂ) :=
  ⟨fun x => ((ν x).1 p.1.1 - (ν x).1 p.1.2)⁻¹,
    (((NormalFormCoord ν p.1.1).continuous.sub (NormalFormCoord ν p.1.2).continuous)).inv₀
      (fun x => sub_ne_zero.mpr (fun h => p.2 ((ν x).2 h)))⟩

theorem normalFormCoord_mem (i0 k0 : I) (hik : i0 ≠ k0) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) (i : I) :
    NormalFormCoord ν i ∈ Algebra.adjoin ℂ (NormalFormGenerators i0 k0 ν) := by
  by_cases h : i ≠ i0 ∧ i ≠ k0
  · have : NormalFormCoord ν i = NormalFormFreeCoord i0 k0 ν ⟨i, h⟩ := by ext x; rfl
    rw [this]; exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
  · by_cases h2 : i = i0
    · subst h2
      have : NormalFormCoord ν i = 0 := by ext x; exact (hν x).2.1
      rw [this]; exact Subalgebra.zero_mem _
    · have h3 : i = k0 := by by_contra h3; exact h ⟨h2, h3⟩
      subst h3
      have : NormalFormCoord ν i = 1 := by ext x; exact (hν x).2.2
      rw [this]; exact Subalgebra.one_mem _

theorem normalFormInvDifference_mem (i0 k0 : I) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) (p : {p : I × I // p.1 ≠ p.2}) :
    NormalFormInvDifference ν p ∈ Algebra.adjoin ℂ (NormalFormGenerators i0 k0 ν) := by
  refine Algebra.subset_adjoin (Or.inr ⟨p, fun x => ?_⟩)
  rw [NormalFormDifferencePoly, map_sub, eval_normalFormCoordPoly i0 k0 ν hν, eval_normalFormCoordPoly i0 k0 ν hν]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun h => p.2 ((ν x).2 h)))

end

section
variable {I : Type}

theorem moduliFunctionAlgebra_le_adjoin (i0 k0 : I) (hik : i0 ≠ k0) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) :
    ModuliFunctionAlgebra I ≤ Algebra.adjoin ℂ (NormalFormGenerators i0 k0 ν) := by
  unfold ModuliFunctionAlgebra
  refine Algebra.adjoin_le ?_
  rintro f ⟨i, j, k, l, hkl, hf⟩
  have heq : f = (NormalFormCoord ν i - NormalFormCoord ν j) * NormalFormInvDifference ν ⟨(k, l), hkl⟩ := by
    ext x
    have h1 := hf (ν x)
    rw [(hν x).1] at h1
    have hΔ : (ν x).1 k - (ν x).1 l ≠ 0 := sub_ne_zero.mpr (fun h => hkl ((ν x).2 h))
    show f x = ((ν x).1 i - (ν x).1 j) * ((ν x).1 k - (ν x).1 l)⁻¹
    rw [← h1, mul_assoc, mul_inv_cancel₀ hΔ, mul_one]
  rw [heq]
  exact Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (normalFormCoord_mem i0 k0 hik ν hν i)
    (normalFormCoord_mem i0 k0 hik ν hν j)) (normalFormInvDifference_mem i0 k0 ν hν _)

theorem adjoin_le_moduliFunctionAlgebra (i0 k0 : I) (hik : i0 ≠ k0) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) :
    Algebra.adjoin ℂ (NormalFormGenerators i0 k0 ν) ≤ ModuliFunctionAlgebra I := by
  unfold ModuliFunctionAlgebra
  refine Algebra.adjoin_le ?_
  rintro f (⟨j, rfl⟩ | ⟨p, hp⟩)
  · refine Algebra.subset_adjoin ⟨j.1, i0, k0, i0, hik.symm, fun a => ?_⟩
    have hc := normalForm_difference_ratio i0 k0 ν hν a j.1 i0 k0 i0
    rw [(hν _).2.1, (hν _).2.2] at hc
    show (ν (mk a)).1 j.1 * _ = _
    linear_combination hc
  · refine Algebra.subset_adjoin ⟨k0, i0, p.1.1, p.1.2, p.2, fun a => ?_⟩
    have h1 := hp (mk a)
    rw [NormalFormDifferencePoly, map_sub, eval_normalFormCoordPoly i0 k0 ν hν, eval_normalFormCoordPoly i0 k0 ν hν] at h1
    have hc := normalForm_difference_ratio i0 k0 ν hν a k0 i0 p.1.1 p.1.2
    rw [(hν _).2.1, (hν _).2.2] at hc
    linear_combination f (mk a) * hc + (a.1 k0 - a.1 i0) * h1

theorem moduliFunctions_eq_adjoin_generators (i0 k0 : I) (hik : i0 ≠ k0) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) :
    ModuliFunctionAlgebra I = Algebra.adjoin ℂ (NormalFormGenerators i0 k0 ν) :=
  le_antisymm (moduliFunctionAlgebra_le_adjoin i0 k0 hik ν hν) (adjoin_le_moduliFunctionAlgebra i0 k0 hik ν hν)

end
end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
