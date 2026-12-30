import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameRelation.Reduction

noncomputable section

namespace PadicSections
namespace G

theorem valuation_le_iff_valuation_map_le₂ {E : Type} [Field E] (s : ValuationSubring (HE.Cl E)) (g : HE.GK E)
    (hg : ∀ a, g a ∈ s ↔ a ∈ s) (x y : HE.Cl E) :
    s.valuation x ≤ s.valuation y ↔ s.valuation (g x) ≤ s.valuation (g y) := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    constructor
    · intro h; rw [h, map_zero]
    · intro h; exact (map_eq_zero_iff g g.injective).mp h
  · have hgy : g y ≠ 0 := fun h => hy ((map_eq_zero_iff g g.injective).mp h)
    have hy0 : 0 < s.valuation y := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact hy
    have hgy0 : 0 < s.valuation (g y) := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact hgy
    rw [← div_le_one₀ hy0, ← div_le_one₀ hgy0, ← Valuation.map_div, ← Valuation.map_div,
      s.valuation_le_one_iff, s.valuation_le_one_iff, ← map_div₀, hg]

theorem decompositionPreservesValuation_holds : DecompositionPreservesValuation := by
  intro E _ s g hg a
  have hle := valuation_le_iff_valuation_map_le₂ s g hg
  have hlt : ∀ x y, s.valuation x < s.valuation y → s.valuation (g x) < s.valuation (g y) := by
    intro x y h
    rw [lt_iff_not_ge] at h ⊢
    rwa [← hle]
  have hint : IsIntegral E a := Algebra.IsIntegral.isIntegral a
  have hP0 : minpoly E a ≠ 0 := minpoly.ne_zero hint
  have hroot : ∀ k : ℕ, (g ^ k) a ∈ (minpoly E a).rootSet (HE.Cl E) := by
    intro k
    rw [Polynomial.mem_rootSet]
    refine ⟨hP0, ?_⟩
    have h1 : Polynomial.aeval ((g ^ k) a) (minpoly E a) = (g ^ k) (Polynomial.aeval a (minpoly E a)) :=
      (Polynomial.aeval_algHom_apply ((g ^ k : HE.GK E) : HE.Cl E →ₐ[E] HE.Cl E) a _)
    rw [h1, minpoly.aeval, map_zero]
  have hfin : Finite ((minpoly E a).rootSet (HE.Cl E)) :=
    (Polynomial.rootSet_finite (minpoly E a) (HE.Cl E)).to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨(g ^ k) a, hroot k⟩ : (minpoly E a).rootSet (HE.Cl E)))
  have heq' : (g ^ i) a = (g ^ j) a := congrArg Subtype.val heq
  have hstep : ∀ k, (g ^ (k + 1)) a = g ((g ^ k) a) := fun k => by
    rw [pow_succ', AlgEquiv.mul_apply]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hanti : StrictAnti (fun k : ℕ => s.valuation ((g ^ k) a)) := by
      apply strictAnti_nat_of_succ_lt
      intro k
      induction k with
      | zero => simpa [hstep] using h
      | succ k ih =>
        show s.valuation ((g ^ (k + 1 + 1)) a) < s.valuation ((g ^ (k + 1)) a)
        rw [hstep (k + 1), hstep k]
        rw [hstep k] at ih
        exact hlt _ _ ih
    exact hij (hanti.injective (by simp only [heq']))
  · have hmono : StrictMono (fun k : ℕ => s.valuation ((g ^ k) a)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      induction k with
      | zero => simpa [hstep] using h
      | succ k ih =>
        show s.valuation ((g ^ (k + 1)) a) < s.valuation ((g ^ (k + 1 + 1)) a)
        rw [hstep (k + 1), hstep k]
        rw [hstep k] at ih
        exact hlt _ _ ih
    exact hij (hmono.injective (by simp only [heq']))

end G
end PadicSections
