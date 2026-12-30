import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.NontrivialOnBase
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_lt_ne [Algebra.IsAlgebraic E A] (W : ValuationSubring A) (hW : W ≠ ⊤) :
    ∃ e : E, e ≠ 0 ∧ W.valuation (algebraMap E A e) < 1 := by
  by_contra hno
  push Not at hno
  have hle : ∀ e : E, algebraMap E A e ∈ W := by
    intro e
    rw [← ValuationSubring.valuation_le_one_iff]
    by_cases he : e = 0
    · simp [he]
    have h1 := hno e⁻¹ (inv_ne_zero he)
    rw [map_inv₀, map_inv₀, one_le_inv₀ (pos_iff_ne_zero.mpr (by simpa using he))] at h1
    exact h1
  let f : E →+* W := (algebraMap E A).codRestrict W.toSubring hle
  apply hW
  rw [eq_top_iff]
  intro a _
  have hi : IsIntegral E a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  obtain ⟨q, hq, hqa⟩ := hi
  have hI : IsIntegral W a := by
    refine ⟨q.map f, hq.map f, ?_⟩
    have hc : (algebraMap W A).comp f = algebraMap E A := by ext e; rfl
    rw [Polynomial.eval₂_map, hc]
    exact hqa
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := A)).mp hI
  rw [← hy]
  exact y.2

theorem exists_isUniformizerAtPlace_valuation_lt_one [Algebra.IsAlgebraic E A] (W : ValuationSubring A) (hW : W ≠ ⊤) {t : E}
    (ht : IsUniformizerAtPlace E A W t) : ∃ u : E, IsUniformizerAtPlace E A W u ∧
      W.valuation (algebraMap E A u) < 1 ∧ (u = t ∨ u = t⁻¹) := by
  obtain ⟨e, he0, he⟩ := exists_lt_ne (E := E) W hW
  obtain ⟨k, hk⟩ := ht.2 e he0
  have hne : W.valuation (algebraMap E A t) ≠ 1 := by
    intro h1; rw [hk, h1, one_zpow] at he; exact lt_irrefl _ he
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨t, ht, hlt, Or.inl rfl⟩
  · refine ⟨t⁻¹, ⟨inv_ne_zero ht.1, fun x hx => ?_⟩, ?_, Or.inr rfl⟩
    · obtain ⟨m, hm⟩ := ht.2 x hx
      exact ⟨-m, by rw [hm, map_inv₀, map_inv₀, inv_zpow', neg_neg]⟩
    · rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt

end G
end PadicSections
