import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatements
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence

namespace PadicSections
namespace G

theorem mem_valuationSubring_of_isIntegral₁₀ {E A : Type} [Field E] [Field A] [Algebra E A] (W : ValuationSubring A)
    (hE : ∀ e : E, algebraMap E A e ∈ W) {a : A} (ha : IsIntegral E a) : a ∈ W := by
  obtain ⟨f, hm, hf⟩ := ha
  rw [← ValuationSubring.valuation_le_one_iff]
  by_contra hlt
  push Not at hlt
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at hm; exact hm
    subst hc
    simp at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  have hf2 := congrArg W.valuation hf
  rw [Valuation.map_neg, map_pow] at hf2
  revert hf2
  refine ne_of_lt (Valuation.map_sum_lt _ ?_ ?_)
  · simp [hn, (hlt.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro i hi
    exact mul_lt_of_le_one_of_lt ((ValuationSubring.valuation_le_one_iff _ _).mpr (hE _))
      (pow_lt_pow_right₀ hlt hi)


theorem valuation_eq_one_of_mem_of_inv_mem₁₀ {A : Type} [Field A] (W : ValuationSubring A) {x : A} (hx0 : x ≠ 0)
    (h1 : x ∈ W) (h2 : x⁻¹ ∈ W) : W.valuation x = 1 := by
  have a1 := (ValuationSubring.valuation_le_one_iff _ _).mpr h1
  have a2 := (ValuationSubring.valuation_le_one_iff _ _).mpr h2
  rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr (by simpa using hx0))] at a2
  exact le_antisymm a1 a2

theorem closurePlaceHasUniformizer_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : ClosurePlaceHasUniformizer p ka E A := by
  intro hS W hW
  obtain ⟨-, hfin, -, hF, hAC⟩ := hS
  have : Algebra.IsAlgebraic E A := hAC.isAlgebraic
  set V0 := W.comap (algebraMap E A) with hV0d
  have hmem : ∀ c : E, c ∈ V0 ↔ algebraMap E A c ∈ W := fun c => ValuationSubring.mem_comap
  have hka : ∀ c : ka, algebraMap ka E c ∈ V0 := by
    intro c
    rw [hmem]
    have : Fintype ka := Fintype.ofFinite ka
    by_cases hc : c = 0
    · rw [hc, map_zero, map_zero]; exact W.zero_mem
    have h1 : 1 < Fintype.card ka := Fintype.one_lt_card
    refine mem_valuationSubring_of_pow_eq_one W (m := Fintype.card ka - 1) (by omega) ?_
    rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one, map_one]
  have hV0 : V0 ≠ ⊤ := by
    intro h
    apply hW
    ext a
    simp only [ValuationSubring.mem_top, iff_true]
    refine mem_valuationSubring_of_isIntegral₁₀ W (fun e => ?_) (Algebra.IsAlgebraic.isAlgebraic (R := E) a).isIntegral
    rw [← hmem, h]; exact ValuationSubring.mem_top e
  let V : PadicSections.B.HPlace ka E := ⟨V0, hka, hV0⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have hvt := PadicSections.B.Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun h => hvt (by rw [h, map_zero])
  refine ⟨t, ht0, fun e he => ?_⟩
  have key : ∀ c : E, c ∈ V0 → c ≠ 0 → ∃ m : ℕ,
      W.valuation (algebraMap E A c) = W.valuation (algebraMap E A t) ^ m := by
    intro c hc hc0
    obtain ⟨m, u, hu, hu', hcu⟩ := exists_unit_mul_unif_pow hF V ht c hc hc0
    have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at hcu; exact hc0 hcu
    refine ⟨m, ?_⟩
    have h1 : W.valuation (algebraMap E A u) = 1 :=
      valuation_eq_one_of_mem_of_inv_mem₁₀ W (by simpa using hu0) ((hmem u).mp hu) (by
        rw [← map_inv₀]; exact (hmem _).mp hu')
    rw [hcu, map_mul, map_pow, map_mul, map_pow, h1, one_mul]
  rcases V0.mem_or_inv_mem e with h | h
  · obtain ⟨m, hm⟩ := key e h he
    exact ⟨m, by rw [hm, zpow_natCast]⟩
  · obtain ⟨m, hm⟩ := key e⁻¹ h (inv_ne_zero he)
    refine ⟨-(m : ℤ), ?_⟩
    rw [map_inv₀, map_inv₀] at hm
    rw [zpow_neg, zpow_natCast, ← hm, inv_inv]

end G
end PadicSections
