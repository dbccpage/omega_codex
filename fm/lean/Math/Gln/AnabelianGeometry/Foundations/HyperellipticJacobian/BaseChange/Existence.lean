import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.TestCurveStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

open K

theorem s4Exists_proof : HyperellipticFunctionFieldExists.{u} := by
  intro Om _ f _ _ _
  let p : (RatFunc Om)[X] := X ^ 2 - C (algebraMap Om[X] (RatFunc Om) f)
  let q : (RatFunc Om)[X] := factor p
  have : Fact (Irreducible q) := ⟨irreducible_factor p⟩
  have hp : p.natDegree ≠ 0 := by
    have : p.natDegree = 2 := by unfold p; compute_degree!
    omega
  have hq : q ∣ p := factor_dvd_of_natDegree_ne_zero hp
  let x : AdjoinRoot q := algebraMap (RatFunc Om) (AdjoinRoot q) RatFunc.X
  let y : AdjoinRoot q := AdjoinRoot.root q
  have hinj : Function.Injective (algebraMap (RatFunc Om) (AdjoinRoot q)) :=
    (algebraMap (RatFunc Om) (AdjoinRoot q)).injective
  have hx : ∀ a : Om[X], aeval x a =
      algebraMap (RatFunc Om) (AdjoinRoot q) (algebraMap Om[X] (RatFunc Om) a) := by
    intro a
    rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  refine ⟨AdjoinRoot q, inferInstance, inferInstance, ⟨⟨x, y, ?_, ?_, ?_⟩⟩⟩
  · have h0 : AdjoinRoot.mk q p = 0 := (AdjoinRoot.mk_eq_zero).mpr hq
    rw [← AdjoinRoot.aeval_eq] at h0
    unfold p at h0
    simp only [map_sub, map_pow, aeval_X, aeval_C] at h0
    rw [hx]
    exact sub_eq_zero.mp h0
  · exact (transcendental_algebraMap_iff hinj).mpr (RatFunc.transcendental_X)
  · rw [eq_top_iff]
    intro z _
    set E := IntermediateField.adjoin Om ({x, y} : Set (AdjoinRoot q)) with hE
    have hxE : x ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
    have hyE : y ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
    have hP : ∀ a : Om[X],
        algebraMap (RatFunc Om) (AdjoinRoot q) (algebraMap Om[X] (RatFunc Om) a) ∈ E := by
      intro a
      rw [← hx, show x = E.val ⟨x, hxE⟩ from rfl, aeval_algHom_apply]
      exact SetLike.coe_mem _
    have hK : ∀ c : RatFunc Om, algebraMap (RatFunc Om) (AdjoinRoot q) c ∈ E := by
      intro c
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Om[X]) c
      rw [map_div₀]
      exact div_mem (hP a) (hP b)
    induction z using AdjoinRoot.induction_on with
    | ih g =>
      rw [← AdjoinRoot.aeval_eq]
      refine Polynomial.induction_on g ?_ ?_ ?_
      · intro a; rw [aeval_C]; exact hK a
      · intro g1 g2 h1 h2; rw [map_add]; exact add_mem h1 h2
      · intro n a _
        rw [map_mul, aeval_C, map_pow, aeval_X]
        exact mul_mem (hK a) (pow_mem hyE _)

end J
end PadicSections
