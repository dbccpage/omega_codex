import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.ConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection

namespace AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] {M' : Type} [Field M']
  [Algebra (RatFunc Ω) M'] [FiniteDimensional (RatFunc Ω) M'] [Algebra Ω M'] [IsScalarTower Ω (RatFunc Ω) M']
  {ι : M →+* M'}

theorem map_mem_place_iff_of_over {V' : Place Ω M'} {V : Place k M} (h : Over ι V' V) (a : M) : ι a ∈ V'.1 ↔ a ∈ V.1 := by
  rw [← h]
  rfl

theorem val_le_over {V' : Place Ω M'} {V : Place k M} (h : Over ι V' V) {a c : M}
    (hac : V.1.valuation a ≤ V.1.valuation c) : V'.1.valuation (ι a) ≤ V'.1.valuation (ι c) := by
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, le_zero_iff, Valuation.zero_iff] at hac
    subst hac
    simp
  · have hc' : ι c ≠ 0 := (map_ne_zero ι).2 hc
    rw [ext_val_le_iff V'.1 hc', ← map_div₀, map_mem_place_iff_of_over h]
    exact (ext_val_le_iff V.1 hc a).1 hac

theorem val_lt_over (hι : IsConstExt k Ω ι) {V' : Place Ω M'} {V : Place k M} (h : Over ι V' V) {a c : M}
    (hac : V.1.valuation a < V.1.valuation c) : V'.1.valuation (ι a) < V'.1.valuation (ι c) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hac
    exact not_lt_zero hac
  have hc' : ι c ≠ 0 := (map_ne_zero ι).2 hc
  have h0 : 0 < V.1.valuation c := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hc
  have h0' : 0 < V'.1.valuation (ι c) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hc'
  have e : V.1.valuation (a / c) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ h0]
    exact hac
  have e' := (valuation_lt_one_over_thm hι h (a / c)).2 e
  rw [map_div₀, Valuation.map_div, div_lt_one₀ h0'] at e'
  exact e'

theorem valuation_combination_eq_largest_term (hι : IsConstExt k Ω ι) {V' : Place Ω M'} {V : Place k M} (h : Over ι V' V) {n : ℕ}
    (hn : 0 < n) (θ : Fin n → Ω) (hθ : LinearIndependent k θ) (f : Fin n → M) :
    ∃ j0, V'.1.valuation (∑ i, algebraMap Ω M' (θ i) * ι (f i)) = V'.1.valuation (ι (f j0)) ∧
      ∀ j, V.1.valuation (f j) ≤ V.1.valuation (f j0) := by
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => V.1.valuation (f j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmax : ∀ j, V.1.valuation (f j) ≤ V.1.valuation (f j0) := fun j => hj0 j (Finset.mem_univ _)
  refine ⟨j0, ?_, hmax⟩
  by_cases hf : f j0 = 0
  · have hall : ∀ j, f j = 0 := fun j => by
      have := hmax j
      rwa [hf, map_zero, le_zero_iff, Valuation.zero_iff] at this
    simp [hall]
  · exact valuation_sum_eq_of_linearIndependent hι h (fun g hg => exists_value_thm V hg) θ hθ f j0 hf hmax

theorem val_term_le (hι : IsConstExt k Ω ι) {V' : Place Ω M'} {V : Place k M} (h : Over ι V' V) {n : ℕ}
    (θ : Fin n → Ω) (hθ : LinearIndependent k θ) (f : Fin n → M) (j : Fin n) :
    V'.1.valuation (ι (f j)) ≤ V'.1.valuation (∑ i, algebraMap Ω M' (θ i) * ι (f i)) := by
  obtain ⟨j0, e, hmax⟩ := valuation_combination_eq_largest_term hι h (Fin.pos j) θ hθ f
  rw [e]
  exact val_le_over h (hmax j)
end

end AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
