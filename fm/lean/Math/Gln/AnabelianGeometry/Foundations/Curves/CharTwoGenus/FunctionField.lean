import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.FunctionField

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def KloostermanElementAdjoin (a : K) (z : Y) : IntermediateField.adjoin K ({z} : Set Y) :=
  IntermediateField.AdjoinSimple.gen K z ^ 21 +
    (algebraMap K (IntermediateField.adjoin K ({z} : Set Y)) a /
      IntermediateField.AdjoinSimple.gen K z) ^ 21

theorem kloostermanElementAdjoin_coe (a : K) (z : Y) :
    ((KloostermanElementAdjoin a z : IntermediateField.adjoin K ({z} : Set Y)) : Y) =
      z ^ 21 + (algebraMap K Y a / z) ^ 21 := by
  simp [KloostermanElementAdjoin]

def KloostermanQuadraticPoly (a : K) (z : Y) : (IntermediateField.adjoin K ({z} : Set Y))[X] :=
  X ^ 2 + X - C (KloostermanElementAdjoin a z)

theorem kloostermanQuadraticPoly_monic (a : K) (z : Y) : (KloostermanQuadraticPoly a z).Monic := by
  unfold KloostermanQuadraticPoly
  rw [add_sub_assoc]
  apply Polynomial.monic_X_pow_add
  calc degree (X - C _ : (IntermediateField.adjoin K ({z} : Set Y))[X]) ≤ 1 := by
        compute_degree
    _ < 2 := by norm_num

theorem kloostermanQuadraticPoly_natDegree (a : K) (z : Y) : (KloostermanQuadraticPoly a z).natDegree = 2 := by
  unfold KloostermanQuadraticPoly
  rw [add_sub_assoc, natDegree_add_eq_left_of_natDegree_lt] <;> simp only [natDegree_X_pow]
  calc natDegree (X - C _ : (IntermediateField.adjoin K ({z} : Set Y))[X]) ≤ 1 := by
        compute_degree
    _ < 2 := by norm_num

theorem kloostermanQuadraticPoly_aeval {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21) :
    aeval y (KloostermanQuadraticPoly a z) = 0 := by
  unfold KloostermanQuadraticPoly
  simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
  rw [IntermediateField.algebraMap_apply, kloostermanElementAdjoin_coe, hy, sub_self]

theorem isIntegral_adjoin_of_kloosterman_equation {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21) :
    IsIntegral (IntermediateField.adjoin K ({z} : Set Y)) y :=
  ⟨KloostermanQuadraticPoly a z, kloostermanQuadraticPoly_monic a z, by rw [← aeval_def]; exact kloostermanQuadraticPoly_aeval hy⟩

theorem finrank_adjoin_le_two_of_kloosterman_equation {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    FiniteDimensional (IntermediateField.adjoin K ({z} : Set Y)) Y ∧
      Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y ≤ 2 := by
  have hint := isIntegral_adjoin_of_kloosterman_equation hy
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hr := IntermediateField.adjoin.finrank hint
  rw [adjoin_simple_adjoin_simple_eq_top hgen] at hfd hr
  refine ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, ?_⟩
  rw [IntermediateField.finrank_top'] at hr
  rw [hr]
  have hP0 : KloostermanQuadraticPoly a z ≠ 0 := (kloostermanQuadraticPoly_monic a z).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (A := IntermediateField.adjoin K ({z} : Set Y)) (x := y)
    hP0 (kloostermanQuadraticPoly_aeval hy)
  have := natDegree_le_natDegree hd
  rwa [kloostermanQuadraticPoly_natDegree a z] at this

theorem isFunField_of_kloosterman_equation [IsAlgClosed K] {a : K} {z y : Y} (hz : Transcendental K z)
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    B.IsFunField K Y := by
  classical
  refine ⟨⟨{z, y}, ?_⟩, ⟨z, hz, ?_⟩, fun b hb => mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed b hb⟩
  · rw [eq_top_iff]
    intro b _
    simpa using hgen b
  · have := (finrank_adjoin_le_two_of_kloosterman_equation hy hgen).1
    exact Algebra.IsAlgebraic.of_finite _ _

theorem mem_valuationSubring_of_sq_add_self_mem (V : ValuationSubring Y) {y : Y} (h : y ^ 2 + y ∈ V) : y ∈ V := by
  by_contra hyV
  have hy1 : 1 < V.valuation y := by
    rw [← not_le, V.valuation_le_one_iff]; exact hyV
  have hlt : V.valuation y < V.valuation y ^ 2 := by
    calc V.valuation y = V.valuation y ^ 1 := (pow_one _).symm
      _ < V.valuation y ^ 2 := pow_lt_pow_right₀ hy1 (by norm_num)
  have h1 : V.valuation (y ^ 2 + y) = V.valuation y ^ 2 := by
    rw [← map_pow]; exact Valuation.map_add_eq_of_lt_left _ (by rwa [map_pow])
  have h2 : V.valuation (y ^ 2 + y) ≤ 1 := (V.valuation_le_one_iff _).2 h
  rw [h1] at h2
  exact absurd (lt_of_lt_of_le (hy1.trans hlt) h2) (lt_irrefl _)

end G
end PadicSections
