import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.FiniteSubalgebra
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.ClearingDenominators

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ChoiceFromFunctionField

open FrobeniusLevelData FunctionFieldCuspElement PowerCongruenceModPrime IntegralLiftMultiplication IntegralLiftLocalization

variable {X : FrobeniusLevelData}

theorem isUnit_of_red_eq_red_unit (hX : X.IsFrobeniusLevelData) {a u : X.A} (hu : IsUnit u) (h : X.red a = X.red u) : IsUnit a := by
  have hn : IsNilpotent (a - u) := by
    refine isNilpotent_of_mem_pIdeal hX ?_
    rw [← hX.2.2.2.2.2.2.2.2.2.2.2.2.1, RingHom.mem_ker, map_sub, h, sub_self]
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [add_sub_cancel] at this

theorem isUnit_coordinate_mul_cuspPolynomial (hX : X.IsFrobeniusLevelData) (hyD : X.yD ≠ 0) : IsUnit (X.Dt.y * X.EvalAtCoordinate X.D0) := by
  have hrange := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have : X.yD⁻¹ ∈ Set.range X.red := by
    rw [hrange]; exact ⟨1, one_mem _, 1, by simp⟩
  obtain ⟨w, hw⟩ := this
  have h1 : IsUnit (X.Dt.y * X.EvalAtCoordinate X.D0 * w) :=
    isUnit_of_red_eq_red_unit hX isUnit_one (by rw [map_mul, red_coordinate_mul_cuspPolynomial, hw, map_one, mul_inv_cancel₀ hyD])
  exact isUnit_of_mul_isUnit_left h1

theorem pow_q_pow_eq_of_red_eq (hX : X.IsFrobeniusLevelData) {a a' : X.A} (h : X.red a = X.red a') :
    a ^ (X.q ^ (X.κ - 1)) = a' ^ (X.q ^ (X.κ - 1)) := by
  refine pow_q_pow_congr_of_sub_mem_pIdeal hX ?_
  rw [← hX.2.2.2.2.2.2.2.2.2.2.2.2.1, RingHom.mem_ker, map_sub, h, sub_self]

theorem choice_exists_of_allIntegralClosureFacts (hKS : AllIntegralClosureFacts) : NilpotenceDefinitions.IntegralLiftChoiceExists := by
  intro X hX n0 x0 _
  have hK := hKS X hX
  obtain ⟨La, T, hLT, hyT, hredT⟩ := exists_subalgebra_red_image_eq_integral hX hK
  obtain ⟨hyD, -, s, hs, hs0, hcusp, ⟨m1, o1, ho1, hso⟩, ⟨e, b, hb, hsb⟩, hh⟩ := hK
  have liftT : ∀ o, IsIntegral (ReducedCoordinateRing X) o → ∃ a ∈ T, X.red a = o := by
    intro o ho
    have : o ∈ X.red '' (T : Set X.A) := by rw [hredT]; exact ho
    obtain ⟨a, ha, e⟩ := this
    exact ⟨a, ha, e⟩
  have hmem : ∀ z, z ∈ NilpotenceDefinitions.R0 X La ↔ z ∈ T := fun z => by
    rw [← SetLike.mem_coe, hLT, SetLike.mem_coe]
  obtain ⟨st, hst, hsr⟩ := liftT s hs
  set N := X.q ^ (X.κ - 1) with hNdef
  have hN1 : 1 ≤ N := one_le_q_pow_kappa_sub_one hX
  refine ⟨La, st ^ N, (hmem 1).2 (one_mem T),
    fun a ha b hb => (hmem _).2 (mul_mem ((hmem a).1 ha) ((hmem b).1 hb)),
    ⟨st, (hmem _).2 hst, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLT, hredT]
    ext o
    exact (mem_integralClosure_iff _ _).symm
  · rw [map_pow, hsr]; exact pow_ne_zero _ hs0
  · intro v hv hy
    rw [map_pow, hsr, map_pow, pow_lt_one_iff (by omega)]
    exact hcusp v hv hy
  · obtain ⟨bt, hbt, hbr⟩ := liftT b hb
    refine ⟨e, X.Dt.y ^ (N - 1) * bt ^ N,
      (hmem _).2 (mul_mem (pow_mem hyT _) (pow_mem hbt _)), ?_⟩
    have h1 : (st ^ e) ^ N = (X.Dt.y * bt) ^ N :=
      pow_q_pow_eq_of_red_eq hX (by rw [map_pow, hsr, map_mul, hbr, hsb])
    rw [← pow_mul, mul_comm N e, pow_mul, h1, mul_pow, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hN1]
  · intro i
    obtain ⟨m, h1, h2⟩ := hh i
    obtain ⟨c1, hc1, hr1⟩ := liftT _ h1
    obtain ⟨c2, hc2, hr2⟩ := liftT _ h2
    refine ⟨m, (hmem _).2 ?_, (hmem _).2 ?_⟩
    · have : (st ^ N) ^ m * X.H i = (st ^ m * (X.h i : X.A)) ^ N := by
        unfold FrobeniusLevelData.H; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N m]
      rw [this, pow_q_pow_eq_of_red_eq hX (a' := c1) (by rw [map_mul, map_pow, hsr, hr1]; rfl)]
      exact pow_mem hc1 _
    · have : (st ^ N) ^ m * (((X.h i)⁻¹ : X.Aˣ) : X.A) ^ N =
          (st ^ m * (((X.h i)⁻¹ : X.Aˣ) : X.A)) ^ N := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N m]
      rw [this, pow_q_pow_eq_of_red_eq hX (a' := c2) (by rw [map_mul, map_pow, hsr, hr2, map_units_inv]; rfl)]
      exact pow_mem hc2 _
  · refine IsUnit.pow _ ?_
    obtain ⟨ot, hot, hor⟩ := liftT o1 ho1
    have hu : IsUnit (st * ot) :=
      isUnit_of_red_eq_red_unit hX ((isUnit_coordinate_mul_cuspPolynomial hX hyD).pow m1)
        (by rw [map_mul, hsr, hor, hso, map_pow, red_coordinate_mul_cuspPolynomial])
    exact isUnit_of_mul_isUnit_left hu
  · intro a
    obtain ⟨m, hm⟩ := exists_coordinate_mul_cuspPolynomial_pow_mul_mem hX hyD hyT hredT a
    exact ⟨m, (hmem _).2 hm⟩

end ChoiceFromFunctionField
end Hzk
end G
end PadicSections
