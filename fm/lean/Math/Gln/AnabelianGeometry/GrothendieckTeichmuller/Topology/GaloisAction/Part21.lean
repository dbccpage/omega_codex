import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part20

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Topology

section
variable {I : Type}

theorem isEmbedding_normalFormFreeCoord (i0 k0 : I) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) :
    IsEmbedding (fun x j => NormalFormFreeCoord i0 k0 ν j x) := by
  set F : M I → ({i : I // i ≠ i0 ∧ i ≠ k0} → ℂ) := fun x j => NormalFormFreeCoord i0 k0 ν j x
  set E : ({i : I // i ≠ i0 ∧ i ≠ k0} → ℂ) → I → ℂ := fun v i => MvPolynomial.eval v (NormalFormCoordPoly i0 k0 i)
  have hF : Continuous F := continuous_pi fun j => (NormalFormFreeCoord i0 k0 ν j).continuous
  have hEc : Continuous E := continuous_pi fun i => MvPolynomial.continuous_eval _
  have hEF : E ∘ F = Subtype.val ∘ ν := by
    funext x; funext i; exact eval_normalFormCoordPoly i0 k0 ν hν x i
  have hind : IsInducing (E ∘ F) := by
    rw [hEF]
    exact (IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding (f := mk) (g := ν)
      (fun a => (hν a).1) mk.continuous ν.continuous)).isInducing
  refine ⟨IsInducing.of_comp hF hEc hind, fun x y hxy => ?_⟩
  have h1 : (Subtype.val ∘ ν) x = (Subtype.val ∘ ν) y := by
    rw [← hEF]; exact congrArg E hxy
  have h2 : ν x = ν y := Subtype.ext h1
  rw [← (hν x).1, ← (hν y).1, h2]

end

section
variable {I : Type}

theorem normalFormCoordPoly_first_eq_zero (i0 k0 : I) : NormalFormCoordPoly i0 k0 i0 = 0 := by simp [NormalFormCoordPoly]
theorem normalFormCoordPoly_second_eq_one (i0 k0 : I) (hik : i0 ≠ k0) : NormalFormCoordPoly i0 k0 k0 = 1 := by
  simp [NormalFormCoordPoly, hik.symm]
theorem normalFormCoordPoly_eq_X (i0 k0 : I) (j : {i : I // i ≠ i0 ∧ i ≠ k0}) :
    NormalFormCoordPoly i0 k0 j.1 = MvPolynomial.X j := by
  rw [NormalFormCoordPoly, dif_pos j.2]

theorem range_normalFormFreeCoord (i0 k0 : I) (hik : i0 ≠ k0) (ν : C(M I, PlaneConfiguration I))
    (hν : ∀ a, mk (ν a) = a ∧ (ν a).1 i0 = 0 ∧ (ν a).1 k0 = 1) :
    Set.range (fun x j => NormalFormFreeCoord i0 k0 ν j x) =
      {v | ∀ p, MvPolynomial.eval v (NormalFormDifferencePoly i0 k0 p) ≠ 0} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    intro p
    rw [NormalFormDifferencePoly, map_sub, eval_normalFormCoordPoly i0 k0 ν hν, eval_normalFormCoordPoly i0 k0 ν hν]
    exact sub_ne_zero.mpr (fun h => p.2 ((ν x).2 h))
  · intro hv
    have hinj : Function.Injective (fun i => MvPolynomial.eval v (NormalFormCoordPoly i0 k0 i)) := by
      intro i j h
      by_contra hne
      apply hv ⟨(i, j), hne⟩
      rw [NormalFormDifferencePoly, map_sub, sub_eq_zero]
      exact h
    obtain ⟨a, ha⟩ : ∃ a : PlaneConfiguration I, ∀ i, a.1 i = MvPolynomial.eval v (NormalFormCoordPoly i0 k0 i) :=
      ⟨⟨_, hinj⟩, fun _ => rfl⟩
    refine ⟨mk a, funext fun j => ?_⟩
    have hc := normalForm_difference_ratio i0 k0 ν hν a j.1 i0 k0 i0
    rw [ha, ha, ha, normalFormCoordPoly_first_eq_zero, normalFormCoordPoly_second_eq_one i0 k0 hik, normalFormCoordPoly_eq_X, (hν _).2.1, (hν _).2.2] at hc
    simp only [map_zero, map_one, MvPolynomial.eval_X, sub_zero, mul_one] at hc
    exact hc

end
end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
