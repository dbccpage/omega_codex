import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.Reciprocity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K]

theorem valuation_aut_lt_one_iff_of_mem_iff (h : HE.GK K) (w w' : ValuationSubring (HE.Cl K))
    (hs : ∀ a, h a ∈ w ↔ a ∈ w') (b : HE.Cl K) :
    w.valuation (h b) < 1 ↔ w'.valuation b < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, hs,
    map_eq_zero_iff _ h.injective]

theorem valuation_sub_lt_one_of_sub_lt_one (w : ValuationSubring (HE.Cl K)) {a b c : HE.Cl K}
    (h1 : w.valuation (a - c) < 1) (h2 : w.valuation (b - c) < 1) : w.valuation (a - b) < 1 := by
  have : a - b = (a - c) - (b - c) := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)

theorem frobAt_conj (h g : HE.GK K) (w w' : ValuationSubring (HE.Cl K))
    (hs : ∀ a, h a ∈ w ↔ a ∈ w') (hb : HE.below w = HE.below w') (hg : HE.FrobAt g w') :
    HE.FrobAt (h * g * h⁻¹) w := by
  have hs' : ∀ a, a ∈ w ↔ h⁻¹ a ∈ w' := fun a => by
    rw [← hs]; simp
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [hs', hs']
    simp only [AlgEquiv.mul_apply]
    rw [show h⁻¹ (h (g (h⁻¹ a))) = g (h⁻¹ a) by simp]
    exact hg.1 _
  · have hq := congrArg (fun V : ValuationSubring K => Nat.card (IsLocalRing.ResidueField V)) hb
    rw [hq]
    have := hg.2 (h⁻¹ a) ((hs' a).1 ha)
    rw [← valuation_aut_lt_one_iff_of_mem_iff h w w' hs] at this
    convert this using 2
    simp [AlgEquiv.mul_apply, map_sub, map_pow]

end FunctionFieldLFunctionRoots
end G
end PadicSections
