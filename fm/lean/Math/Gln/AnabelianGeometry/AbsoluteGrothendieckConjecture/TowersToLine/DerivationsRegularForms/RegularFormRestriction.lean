import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors.FiniteSupport

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem exists_integral_div_dx_mem_of_regular {Ω : Type} [Field Ω] (φ : M →+* Ω) (O : ValuationSubring Ω)
    (hk : ∀ c : k, φ (algebraMap k M c) ∈ O) (g : M) (hg : g ∈ WW (0 : Dv k M)) :
    ∃ sM : M, φ sM ∈ O ∧ dx k M sM ≠ 0 ∧ φ (g / dx k M sM) ∈ O := by
  by_cases hW : O.comap φ = ⊤
  · have hall : ∀ m : M, φ m ∈ O := fun m => by
      have h : m ∈ O.comap φ := by rw [hW]; exact ValuationSubring.mem_top m
      exact h
    refine ⟨algebraMap (RatFunc k) M RatFunc.X, hall _, ?_, hall _⟩
    rw [dx_algebraMap_ratFunc_X]
    exact one_ne_zero
  · let V : Place k M := ⟨O.comap φ, hk, hW⟩
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    have hmem : ∀ m : M, m ∈ V.1 → φ m ∈ O := fun m hm => hm
    refine ⟨t, hmem t ((V.1.valuation_le_one_iff t).1 ht.2.1.le), dx_ne_zero_of_uniformiser V ht, ?_⟩
    apply hmem
    rcases eq_or_ne g 0 with hg0 | hg0
    · rw [hg0, zero_div]
      exact V.1.zero_mem
    · have hdt := dx_ne_zero_of_uniformiser V ht
      have hf0 : g / dx k M t ≠ 0 := div_ne_zero hg0 hdt
      obtain ⟨-, hw⟩ := (w63_Ord k M).1 V t g ht hg0
      obtain ⟨hv, -⟩ := (w63_Ord k M).1 V t (g / dx k M t) ht hf0
      have hord : 0 ≤ ord V (g / dx k M t) := by
        rw [← hw]
        rcases hg with h | h
        · exact absurd h hg0
        · have := h V
          simpa using this
      rw [← V.1.valuation_le_one_iff, hv]
      exact zpow_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht.1)) ht.2.1.le hord

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
