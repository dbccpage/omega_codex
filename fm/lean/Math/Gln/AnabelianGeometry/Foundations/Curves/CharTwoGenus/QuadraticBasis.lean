import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.FunctionField

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem minpoly_eq_kloostermanQuadraticPoly {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y))
    (hrk : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2) :
    minpoly (IntermediateField.adjoin K ({z} : Set Y)) y = KloostermanQuadraticPoly a z := by
  have hint := isIntegral_adjoin_of_kloosterman_equation hy
  have hr := IntermediateField.adjoin.finrank hint
  rw [adjoin_simple_adjoin_simple_eq_top hgen, IntermediateField.finrank_top', hrk] at hr
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (kloostermanQuadraticPoly_monic a z)
    (minpoly.dvd _ _ (kloostermanQuadraticPoly_aeval hy)) ?_).symm
  rw [kloostermanQuadraticPoly_natDegree, ← hr]

theorem aeval_add_one_kloostermanQuadraticPoly [CharP K 2] {a : K} {z y : Y}
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21) :
    aeval (y + 1) (KloostermanQuadraticPoly a z) = 0 := by
  unfold KloostermanQuadraticPoly
  simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
  rw [IntermediateField.algebraMap_apply, kloostermanElementAdjoin_coe]
  have h2 : (2 : Y) = 0 := by
    rw [← map_ofNat (algebraMap K Y) 2, CharTwo.two_eq_zero, map_zero]
  linear_combination hy + (y + 1) * h2

theorem exists_algHom_map_eq_add_one_over_adjoin [CharP K 2] {a : K} {z y : Y}
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y))
    (hrk : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2) :
    ∃ σ : Y →ₐ[IntermediateField.adjoin K ({z} : Set Y)] Y, σ y = y + 1 := by
  have hint := isIntegral_adjoin_of_kloosterman_equation hy
  have htop := adjoin_simple_adjoin_simple_eq_top hgen
  have hmem : y + 1 ∈ (minpoly (IntermediateField.adjoin K ({z} : Set Y)) y).aroots Y := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hint, by rw [minpoly_eq_kloostermanQuadraticPoly hy hgen hrk]; exact aeval_add_one_kloostermanQuadraticPoly hy⟩
  let σ0 := (IntermediateField.algHomAdjoinIntegralEquiv _ hint).symm ⟨y + 1, hmem⟩
  refine ⟨σ0.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    IntermediateField.topEquiv.symm.toAlgHom), ?_⟩
  have e : ((IntermediateField.equivOfEq htop).symm (IntermediateField.topEquiv.symm y)) =
      IntermediateField.AdjoinSimple.gen _ y := by
    ext; rfl
  show σ0 ((IntermediateField.equivOfEq htop).symm (IntermediateField.topEquiv.symm y)) = y + 1
  rw [e]
  exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen _ hint _

theorem exists_poly_over_adjoin_aeval_eq {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) (f : Y) :
    ∃ p : (IntermediateField.adjoin K ({z} : Set Y))[X], aeval y p = f := by
  have hint := isIntegral_adjoin_of_kloosterman_equation hy
  have htop := adjoin_simple_adjoin_simple_eq_top hgen
  have hf : f ∈ (IntermediateField.adjoin (IntermediateField.adjoin K ({z} : Set Y))
      ({y} : Set Y)).toSubalgebra := by
    rw [htop]; exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hf
  exact hf

theorem exists_eq_add_mul_over_adjoin {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) (f : Y) :
    ∃ u v : IntermediateField.adjoin K ({z} : Set Y), f = (u : Y) + (v : Y) * y := by
  obtain ⟨p, hp⟩ := exists_poly_over_adjoin_aeval_eq hy hgen f
  have hm := kloostermanQuadraticPoly_monic a z
  have hne : KloostermanQuadraticPoly a z ≠ 1 := by
    intro h1; have := congrArg natDegree h1; rw [kloostermanQuadraticPoly_natDegree] at this; simp at this
  have hdeg : (p %ₘ KloostermanQuadraticPoly a z).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm hne
    rw [kloostermanQuadraticPoly_natDegree] at this
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = p %ₘ KloostermanQuadraticPoly a z := ⟨_, rfl⟩
  rw [← hq] at hdeg
  refine ⟨q.coeff 0, q.coeff 1, ?_⟩
  have h1 : aeval y p = aeval y q := by
    rw [hq]
    have e := modByMonic_add_div p (KloostermanQuadraticPoly a z)
    conv_lhs => rw [← e]
    rw [map_add, map_mul, kloostermanQuadraticPoly_aeval hy, zero_mul, add_zero]
  rw [← hp, h1]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg]
  simp only [map_add, map_mul, aeval_C, aeval_X]
  rw [add_comm]
  rfl

end G
end PadicSections
