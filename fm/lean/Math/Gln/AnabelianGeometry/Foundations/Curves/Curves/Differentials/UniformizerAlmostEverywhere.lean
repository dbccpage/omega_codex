import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.SeparatingElement

namespace PadicSections
namespace V

open B Polynomial

section

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

omit [IsAlgClosed k] in
theorem finite_places_valuation_ne_one (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {f : F} (hf : f ≠ 0) :
    {V : HPlace k F | V.1.valuation f ≠ 1}.Finite := by
  obtain ⟨D, hD⟩ := hdiv f hf
  refine D.support.finite_toSet.subset fun V hV => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hunif V
  exact hV (by rw [hD V t ht, h0, zpow_zero])

omit [IsAlgClosed k] in
theorem finite_places_not_regular (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (f : F) :
    {V : HPlace k F | f ∉ V.1}.Finite := by
  by_cases hf : f = 0
  · subst hf
    exact Set.finite_empty.subset fun V hV => hV V.1.zero_mem
  · refine (finite_places_valuation_ne_one hunif hdiv hf).subset fun V hV h1 => hV ?_
    exact (V.1.valuation_le_one_iff _).1 (le_of_eq h1)

theorem finite_not_isUnif_sub_const (hB : CurveBasicProperties.{0}) (hF : IsFunField k F) {x : F}
    (hx : KaehlerDifferential.D k F x ≠ 0) :
    {V : HPlace k F | ¬ ∃ a : k, IsUnif V (x - algebraMap k F a)}.Finite := by
  classical
  obtain ⟨-, hunif, hdiv, -, -, -, hΩ⟩ := hB k F hF
  have htr := transcendental_of_differential_ne_zero₂ hF hx
  have := isSeparable_adjoin_of_differential_ne_zero hF hΩ hx
  set K := IntermediateField.adjoin k {x} with hK
  obtain ⟨s, hs⟩ := hF.1
  have hrep : ∀ c : F, ∃ pq : k[X] × k[X], aeval x pq.2 ≠ 0 ∧
      (c ∈ K → c * aeval x pq.2 = aeval x pq.1) := by
    intro c
    by_cases hc : c ∈ K
    · obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k c).1 hc
      by_cases hq : aeval x q = 0
      · refine ⟨(0, 1), by simp, fun _ => ?_⟩
        rw [hpq, hq, div_zero]; simp
      · exact ⟨(p, q), hq, fun _ => by rw [hpq, div_mul_cancel₀ _ hq]⟩
    · exact ⟨(0, 1), by simp, fun h => absurd h hc⟩
  choose pq hpq0 hpq using hrep
  have f1 := finite_places_not_regular hunif hdiv x
  have f2 : (⋃ y ∈ (s : Set F), {V : HPlace k F | y ∉ V.1}).Finite :=
    s.finite_toSet.biUnion fun y _ => finite_places_not_regular hunif hdiv y
  have f3 : (⋃ y ∈ (s : Set F), ⋃ i ∈ (Finset.range ((minpoly K y).natDegree + 1) : Set ℕ),
      {V : HPlace k F | ((minpoly K y).coeff i : F) ∉ V.1}).Finite :=
    s.finite_toSet.biUnion fun y _ => (Finset.finite_toSet _).biUnion fun i _ =>
      finite_places_not_regular hunif hdiv _
  have f4 : (⋃ y ∈ (s : Set F), ⋃ i ∈ (Finset.range ((minpoly K y).natDegree + 1) : Set ℕ),
      {V : HPlace k F | V.1.valuation (aeval x (pq ((minpoly K y).coeff i : F)).2) ≠ 1}).Finite :=
    s.finite_toSet.biUnion fun y _ => (Finset.finite_toSet _).biUnion fun i _ =>
      finite_places_valuation_ne_one hunif hdiv (hpq0 _)
  have f5 : (⋃ y ∈ (s : Set F), {V : HPlace k F | V.1.valuation
      (∑ i ∈ Finset.range (minpoly K y).natDegree,
        ((minpoly K y).coeff (i + 1) : F) * ((i + 1 : ℕ) : F) * y ^ i) ≠ 1}).Finite :=
    s.finite_toSet.biUnion fun y _ => finite_places_valuation_ne_one hunif hdiv (minpoly_sum_eq_zero_and_derivative_ne_zero (K := K) y).2
  refine ((((f1.union f2).union f3).union f4).union f5).subset fun V hV => ?_
  by_contra hnot
  apply hV
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, not_or,
    not_exists, not_not, exists_prop] at hnot
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
  obtain ⟨t, ht⟩ := hunif V
  exact separatingFunction_good hF htr s hs pq (fun c hc => hpq c hc) hdiv V ht h1
    (fun y hy => by by_contra h; exact h2 y ⟨hy, h⟩)
    (fun y hy i hi => by by_contra h; exact h3 y ⟨hy, i, hi, h⟩)
    (fun y hy i hi => by by_contra h; exact h4 y ⟨hy, i, hi, h⟩)
    (fun y hy => by by_contra h; exact h5 y ⟨hy, h⟩)

end

end V
end PadicSections
