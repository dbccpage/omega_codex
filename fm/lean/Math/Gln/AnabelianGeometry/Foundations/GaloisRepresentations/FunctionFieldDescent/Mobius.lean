import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem ratFunc_X_sub_one_ne_zero (F : Type) [Field F] : (RatFunc.X : RatFunc F) - 1 ≠ 0 := by
  have h : (algebraMap F[X] (RatFunc F)) (Polynomial.X - Polynomial.C 1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (Polynomial.X_sub_C_ne_zero 1)
  simpa [map_sub, RatFunc.algebraMap_X] using h

def ratFuncXDivXSubOne (F : Type) [Field F] : RatFunc F := RatFunc.X / (RatFunc.X - 1)

theorem ratFuncXDivXSubOne_not_const (F : Type) [Field F] : ¬ ∃ c : F, ratFuncXDivXSubOne F = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 := ratFunc_X_sub_one_ne_zero F
  unfold ratFuncXDivXSubOne at hc
  rw [div_eq_iff h1] at hc
  have h2 : (algebraMap F[X] (RatFunc F)) Polynomial.X =
      (algebraMap F[X] (RatFunc F)) (Polynomial.C c * (Polynomial.X - 1)) := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_one]; exact hc
  have h3 := IsFractionRing.injective F[X] (RatFunc F) h2
  have c1 := congrArg (fun q => Polynomial.coeff q 1) h3
  have c0 := congrArg (fun q => Polynomial.coeff q 0) h3
  simp [Polynomial.coeff_one] at c1 c0
  subst c0
  simp at c1

theorem transcendental_ratFuncXDivXSubOne (F : Type) [Field F] : Transcendental F (ratFuncXDivXSubOne F) :=
  RatFunc.transcendental_of_ne_C _ (ratFuncXDivXSubOne_not_const F)

theorem adjoin_ratFuncXDivXSubOne_eq_top (F : Type) [Field F] :
    IntermediateField.adjoin F {ratFuncXDivXSubOne F} = ⊤ := by
  apply eq_top_iff.mpr
  rw [← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
  have h1 := ratFunc_X_sub_one_ne_zero F
  have hf1 : ratFuncXDivXSubOne F - 1 = 1 / (RatFunc.X - 1) := by
    unfold ratFuncXDivXSubOne; field_simp; ring
  have hX : (RatFunc.X : RatFunc F) = ratFuncXDivXSubOne F / (ratFuncXDivXSubOne F - 1) := by
    rw [hf1]; unfold ratFuncXDivXSubOne; field_simp
  rw [hX]
  have hz := IntermediateField.mem_adjoin_simple_self F (ratFuncXDivXSubOne F)
  exact div_mem hz (sub_mem hz (one_mem _))

def moebiusXDivXSubOneEquiv (F : Type) [Field F] : RatFunc F ≃ₐ[F] RatFunc F :=
  ((RatFunc.algEquivOfTranscendental (ratFuncXDivXSubOne F) (transcendental_ratFuncXDivXSubOne F)).trans
    (IntermediateField.equivOfEq (adjoin_ratFuncXDivXSubOne_eq_top F))).trans IntermediateField.topEquiv

theorem moebiusXDivXSubOneEquiv_X (F : Type) [Field F] :
    moebiusXDivXSubOneEquiv F RatFunc.X = RatFunc.X / (RatFunc.X - 1) := by
  show ((RatFunc.algEquivOfTranscendental (ratFuncXDivXSubOne F) (transcendental_ratFuncXDivXSubOne F) RatFunc.X : RatFunc F)) = _
  rw [RatFunc.algEquivOfTranscendental_X]
  rfl

theorem finiteDimensional_and_isGalois_comp_aut {A B : Type} [Field A] [Field B] [iAB : Algebra A B]
    [hfin : FiniteDimensional A B] [hgal : IsGalois A B] (μ : A ≃+* A) :
    @FiniteDimensional A B _ _ (((algebraMap A B).comp μ.toRingHom).toAlgebra.toModule) ∧
      @IsGalois A _ B _ ((algebraMap A B).comp μ.toRingHom).toAlgebra := by
  let i2 : Algebra A B := ((algebraMap A B).comp μ.toRingHom).toAlgebra
  have hc : (@algebraMap A B _ _ i2).comp (μ.symm : A →+* A) =
      ((RingEquiv.refl B : B ≃+* B) : B →+* B).comp (@algebraMap A B _ _ iAB) := by
    ext x
    show @algebraMap A B _ _ iAB (μ (μ.symm x)) = @algebraMap A B _ _ iAB x
    rw [RingEquiv.apply_symm_apply]
  exact ⟨@Module.Finite.of_equiv_equiv A B A B _ _ _ _ iAB i2 μ.symm (RingEquiv.refl B) hc hfin,
    @IsGalois.of_equiv_equiv A B _ _ iAB A B _ _ i2 hgal μ.symm (RingEquiv.refl B) hc⟩

section Val

variable {Ω : Type} [Field Ω] (w : ValuationSubring Ω) (z : Ω)

theorem valuation_lt_one_of_div_sub_one_lt_one (hz1 : z - 1 ≠ 0) (h : w.valuation (z / (z - 1)) < 1) :
    w.valuation z < 1 := by
  by_contra hge
  rw [not_lt] at hge
  have hpos : 0 < w.valuation (z - 1) := by
    rw [zero_lt_iff]; exact (_root_.map_ne_zero _).2 hz1
  have hle : w.valuation (z - 1) ≤ w.valuation z := by
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_one]; exact max_le le_rfl hge
  rw [map_div₀] at h
  have : 1 ≤ w.valuation z / w.valuation (z - 1) := by
    rw [le_div_iff₀ hpos, one_mul]; exact hle
  exact absurd h (not_lt.mpr this)

theorem valuation_sub_one_lt_one_of_one_lt_div (h : 1 < w.valuation (z / (z - 1))) : w.valuation (z - 1) < 1 := by
  by_contra hge
  rw [not_lt] at hge
  have hpos : 0 < w.valuation (z - 1) := lt_of_lt_of_le zero_lt_one hge
  have hle : w.valuation z ≤ w.valuation (z - 1) := by
    have e : z = (z - 1) + 1 := by ring
    conv_lhs => rw [e]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_one]; exact max_le le_rfl hge
  rw [map_div₀] at h
  have : w.valuation z / w.valuation (z - 1) ≤ 1 := by
    rw [div_le_one₀ hpos]; exact hle
  exact absurd h (not_lt.mpr this)

theorem not_one_lt_valuation_of_lt_one (h : w.valuation z < 1) : ¬ 1 < w.valuation z :=
  not_lt.mpr h.le

theorem not_one_lt_valuation_of_sub_one_lt_one (h : w.valuation (z - 1) < 1) : ¬ 1 < w.valuation z := by
  rw [not_lt]
  have e : z = (z - 1) + 1 := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans ?_
  rw [map_one]; exact max_le h.le le_rfl

end Val

end G
end PadicSections

