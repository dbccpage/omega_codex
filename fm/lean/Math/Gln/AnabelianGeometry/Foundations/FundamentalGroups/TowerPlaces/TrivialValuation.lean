import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

noncomputable section

namespace PadicSections
namespace G

open B

theorem ptCuspDown_top {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (W : ValuationSubring E) (h : ∀ x : K, algebraMap K E x ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  intro a _
  obtain ⟨p, hm, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  let f : K →+* W := (algebraMap K E).codRestrict W.toSubring h
  have hc : (algebraMap W E).comp f = algebraMap K E := by ext x; rfl
  have hi : IsIntegral W a := by
    refine ⟨p.map f, hm.map f, ?_⟩
    rw [Polynomial.eval₂_map, hc]
    exact hp
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := E)).1 hi
  exact y.2

end G
end PadicSections

end
