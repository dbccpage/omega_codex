import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.RootsInValuationRing

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

def comapValuationInclusion₂ {K L : Type} [Field K] [Field L] [Algebra K L] (u : ValuationSubring L) :
    u.comap (algebraMap K L) →+* u where
  toFun k := ⟨algebraMap K L k, ValuationSubring.mem_comap.mp k.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (algebraMap K L) (a : K) (b : K))
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (algebraMap K L) (a : K) (b : K))

theorem comapValuationInclusion₂_coe {K L : Type} [Field K] [Field L] [Algebra K L] (u : ValuationSubring L)
    (k : u.comap (algebraMap K L)) : ((comapValuationInclusion₂ u k : u) : L) = algebraMap K L k := rfl

instance isLocalHom_comapValuationInclusion {K L : Type} [Field K] [Field L] [Algebra K L] (u : ValuationSubring L) :
    IsLocalHom (comapValuationInclusion₂ (K := K) u) := by
  refine ⟨fun k hk => ?_⟩
  rw [valuationSubring_isUnit_iff_not_zero_or_inv_notMem] at hk ⊢
  rw [comapValuationInclusion₂_coe] at hk
  simp only [not_or, not_not] at hk ⊢
  obtain ⟨h1, h2⟩ := hk
  refine ⟨fun h => h1 (by rw [h]; simp), ?_⟩
  rw [ValuationSubring.mem_comap, map_inv₀]
  exact h2

end FamCut
end G
end PadicSections
