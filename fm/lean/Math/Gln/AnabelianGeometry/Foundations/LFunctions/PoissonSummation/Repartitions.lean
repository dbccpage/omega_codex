import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.Characters
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.AdditiveCharacterSums

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def poissonRepartition (pi : B.HPlace ka K → Kˣ) (K0 D : B.HDiv ka K) (f : B.HDiv ka K) (u : divisorQuotientRing f) :
    B.HPlace ka K → K :=
  fun V => if V ∈ f.support then (pi V : K) ^ ((D - K0) V) * liftModDivisor f u V else 0

def twistedFunctionFamily (pi : B.HPlace ka K → Kˣ) (K0 D : B.HDiv ka K) (F : K) : B.HPlace ka K → K :=
  fun V => F * (pi V : K) ^ ((K0 - D) V)

theorem valuation_liftModDivisor_le_one (f : B.HDiv ka K) (u : divisorQuotientRing f) (V : B.HPlace ka K) :
    V.1.valuation (liftModDivisor f u V) ≤ 1 := by
  by_cases hV : V ∈ f.support
  · exact (V.1.valuation_le_one_iff _).2 (isIntegralOnSupport_liftModDivisor f u V hV)
  · unfold liftModDivisor; rw [dif_neg hV, map_zero]; exact zero_le

theorem xi_memA {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (K0 D f : B.HDiv ka K)
    (u : divisorQuotientRing f) : poissonRepartition pi K0 D f u ∈ PadicSections.K.RrA (K0 - D) := by
  intro V t ht
  simp only [poissonRepartition]
  split_ifs with hV
  · rw [map_mul, map_zpow₀, valuation_eq_of_isUnif₁₅ (hpi V) ht]
    calc V.1.valuation t ^ ((D - K0) V) * V.1.valuation (liftModDivisor f u V)
        ≤ V.1.valuation t ^ ((D - K0) V) * 1 := mul_le_mul_right (valuation_liftModDivisor_le_one f u V) _
      _ = V.1.valuation t ^ (-((K0 - D) V)) := by
          rw [mul_one]; congr 1; simp only [Finsupp.sub_apply]; ring
  · simp

theorem poissonRepartition_mem_repartitions {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (K0 D f : B.HDiv ka K)
    (u : divisorQuotientRing f) : poissonRepartition pi K0 D f u ∈ PadicSections.K.RepartitionSpace ka K :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨K0 - D, xi_memA hpi K0 D f u⟩)

theorem close_at {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (K0 D f : B.HDiv ka K)
    (u : divisorQuotientRing f) {V : B.HPlace ka K} (hV : V ∈ f.support) (F : K) :
    V.1.valuation (poissonRepartition pi K0 D f u V - F) ≤ V.1.valuation (pi V : K) ^ (-((K0 - D - f) V)) ↔
      V.1.valuation (twistedFunctionFamily pi K0 D F V - liftModDivisor f u V) ≤ V.1.valuation (pi V : K) ^ (f V) := by
  have hp0 : (pi V : K) ≠ 0 := Units.ne_zero _
  have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
  set e : ℤ := (D - K0) V with he
  have hK : (K0 - D) V = -e := by rw [he]; simp only [Finsupp.sub_apply]; ring
  have hx : poissonRepartition pi K0 D f u V - F = (pi V : K) ^ e * -(twistedFunctionFamily pi K0 D F V - liftModDivisor f u V) := by
    simp only [poissonRepartition, if_pos hV, twistedFunctionFamily, hK, zpow_neg]
    field_simp
    ring
  have hexp : -((K0 - D - f) V) = e + f V := by rw [he]; simp only [Finsupp.sub_apply]; ring
  rw [hx, hexp, map_mul, map_zpow₀, Valuation.map_neg, zpow_add₀ hv0]
  exact mul_le_mul_iff_left_of_ne_zero (zpow_ne_zero _ hv0)


theorem isIntegralOnSupport_twistedFunctionFamily {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (K0 D f : B.HDiv ka K)
    {F : K} (hF : B.InL (K0 - D) F) : isIntegralOnSupport f (twistedFunctionFamily pi K0 D F) := by
  intro V _
  rw [← V.1.valuation_le_one_iff]
  have h := hF V _ (hpi V)
  have hv0 := B.Voc_unif_ne_zero V (hpi V)
  simp only [twistedFunctionFamily, map_mul, map_zpow₀]
  calc V.1.valuation F * V.1.valuation (pi V : K) ^ ((K0 - D) V)
      ≤ V.1.valuation (pi V : K) ^ (-((K0 - D) V)) * V.1.valuation (pi V : K) ^ ((K0 - D) V) :=
        mul_le_mul_left h _
    _ = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]

theorem poissonRepartition_sub_principal_mem_iff {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : B.HDiv ka K}
    (hf : 0 ≤ f) (K0 D : B.HDiv ka K) (u : divisorQuotientRing f) (F : K) :
    poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - f) ↔
      B.InL (K0 - D) F ∧ reduceModDivisor f (twistedFunctionFamily pi K0 D F) = u := by
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  have hoff : ∀ V, V ∉ f.support → (K0 - D - f) V = (K0 - D) V := fun V hV => by
    rw [Finsupp.sub_apply, Finsupp.notMem_support_iff.1 hV, sub_zero]
  have happ : ∀ V, (poissonRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F) V = poissonRepartition pi K0 D f u V - F := fun V => rfl
  constructor
  · intro h
    have hin : ∀ V ∈ f.support, V.1.valuation (twistedFunctionFamily pi K0 D F V - liftModDivisor f u V) ≤
        V.1.valuation (pi V : K) ^ (f V) :=
      fun V hV => (close_at hpi K0 D f u hV F).1 (h V _ (hpi V))
    have hL : B.InL (K0 - D) F := by
      intro V t ht
      rw [← valuation_eq_of_isUnif₁₅ (hpi V) ht]
      by_cases hV : V ∈ f.support
      · have h1 := hin V hV
        have hv0 := B.Voc_unif_ne_zero V (hpi V)
        have hfV : V.1.valuation (pi V : K) ^ (f V) ≤ 1 := by
          have h2 := hf V; rw [Finsupp.zero_apply] at h2
          rw [← zpow_zero (V.1.valuation (pi V : K))]
          exact zpow_le_zpow_of_le_one_of_ne_zero hv0 (hpi V).1.le h2
        have hP : V.1.valuation (twistedFunctionFamily pi K0 D F V) ≤ 1 := by
          have e : twistedFunctionFamily pi K0 D F V = (twistedFunctionFamily pi K0 D F V - liftModDivisor f u V) + liftModDivisor f u V := by ring
          rw [e]
          exact (Valuation.map_add _ _ _).trans (max_le (h1.trans hfV) (valuation_liftModDivisor_le_one f u V))
        simp only [twistedFunctionFamily, map_mul, map_zpow₀] at hP
        calc V.1.valuation F
            = V.1.valuation F * V.1.valuation (pi V : K) ^ ((K0 - D) V) *
                V.1.valuation (pi V : K) ^ (-((K0 - D) V)) := by
              rw [mul_assoc, ← zpow_add₀ hv0, add_neg_cancel, zpow_zero, mul_one]
          _ ≤ 1 * V.1.valuation (pi V : K) ^ (-((K0 - D) V)) := mul_le_mul_left hP _
          _ = _ := one_mul _
      · have := h V _ (hpi V)
        rw [happ, hoff V hV] at this
        simp only [poissonRepartition, if_neg hV, zero_sub, Valuation.map_neg] at this
        exact this
    refine ⟨hL, ?_⟩
    rw [← reduceModDivisor_liftModDivisor f u]
    refine (reduceModDivisor_eq_iff hf hu (isIntegralOnSupport_twistedFunctionFamily hpi K0 D f hL) (isIntegralOnSupport_liftModDivisor f u)).2 fun V hV => ?_
    rw [og_iff_valuation_le (hpi V)]; exact hin V hV
  · rintro ⟨hL, hr⟩ V t ht
    rw [happ, ← valuation_eq_of_isUnif₁₅ (hpi V) ht]
    by_cases hV : V ∈ f.support
    · refine (close_at hpi K0 D f u hV F).2 ?_
      rw [← reduceModDivisor_liftModDivisor f u] at hr
      have := (reduceModDivisor_eq_iff hf hu (isIntegralOnSupport_twistedFunctionFamily hpi K0 D f hL) (isIntegralOnSupport_liftModDivisor f u)).1 hr V hV
      exact (og_iff_valuation_le (hpi V) _ _).1 this
    · rw [hoff V hV]
      simp only [poissonRepartition, if_neg hV, zero_sub, Valuation.map_neg]
      exact hL V _ (hpi V)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
