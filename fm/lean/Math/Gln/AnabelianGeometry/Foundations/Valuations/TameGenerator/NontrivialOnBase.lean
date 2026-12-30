import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_valuation_algebraMap_lt_one_of_ne_top [Algebra.IsAlgebraic E A] (W : ValuationSubring A) (hW : W ≠ ⊤) :
    ∃ e : E, W.valuation (algebraMap E A e) < 1 := by
  by_contra hno
  push Not at hno
  have hle : ∀ e : E, algebraMap E A e ∈ W := by
    intro e
    rw [← ValuationSubring.valuation_le_one_iff]
    by_cases he : e = 0
    · simp [he]
    have h1 := hno e⁻¹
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

end G
end PadicSections
