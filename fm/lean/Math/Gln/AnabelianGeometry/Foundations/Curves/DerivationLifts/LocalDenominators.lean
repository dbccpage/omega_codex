import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.IntegralSpan

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curve_value_mul (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (x y : C.F) (hx : x ∈ V.1) (hy : y ∈ V.1) :
    C.vl V (x * y) = C.vl V x * C.vl V y := by
  obtain ⟨t, -, -, hτ⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
  have hvl := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V _ hτ).2.2.2
  have b1 : ∀ z ∈ V.1, V.1.valuation z ≤ V.1.valuation (t - algebraMap Ω C.F (C.vl V t)) ^ (-(0 : ℤ)) :=
    fun z hz => by rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hz
  have hld := (placeDivisorFourthStatement_holds p K k Ω hp hU C hC V _ x y 0 0 hτ (b1 x hx) (b1 y hy)).1
  rw [add_zero] at hld
  rw [hvl _ (V.1.mul_mem _ _ hx hy), hvl x hx, hvl y hy, hld]

theorem exists_local_denominator_placeValue_eq_one (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (n : ℕ) (a : Fin n → C.F) (ha : ∀ i, a i ∈ V.1) :
    ∃ c ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)), C.vl V c = 1 ∧
      ∀ i, a i * c ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) := by
  have gn4 := (gn_holds₃ p K k Ω hp hU C hC).2.2.2 V
  suffices h : ∀ s : Finset (Fin n), ∃ c ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)),
      C.vl V c = 1 ∧ ∀ i ∈ s, a i * c ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) by
    obtain ⟨c, hc, h1, h2⟩ := h Finset.univ
    exact ⟨c, hc, h1, fun i => h2 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, Submodule.subset_span ⟨C.F₀.one_mem, V.1.one_mem⟩, ?_, by simp⟩
    have := curve_value_algebraMap C V 1
    rwa [map_one] at this
  | insert i s hi ih =>
    obtain ⟨c, hc, hvc, hcs⟩ := ih
    obtain ⟨b, c', hb, hc', hvc', he⟩ := gn4 (a i) (ha i)
    refine ⟨c * c', span_rational_integral_mul_mem C V c c' hc hc', ?_, ?_⟩
    · rw [curve_value_mul p K k Ω hp hU C hC V c c' (mem_place_of_mem_span_inter C V c hc)
        (mem_place_of_mem_span_inter C V c' hc'), hvc, hvc', one_mul]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mul_comm c c', ← mul_assoc, he]; exact span_rational_integral_mul_mem C V b c hb hc
      · rw [← mul_assoc]; exact span_rational_integral_mul_mem C V _ c' (hcs j hj) hc'

end PadicSections.G.Mv
