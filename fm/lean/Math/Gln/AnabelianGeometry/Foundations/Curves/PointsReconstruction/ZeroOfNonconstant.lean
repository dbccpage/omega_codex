import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements

namespace PadicSections
namespace G
open B

theorem AInfH1_exists {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {h : F}
    (hh : h ∉ Set.range (algebraMap k F)) :
    ∃ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) ∧ h ∉ V := by
  have hni : h ∉ (integralClosure k F).toSubring := by
    intro hm
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
      (K := integralClosure k F)).2 ⟨h, hm⟩
    exact hh ⟨c, by simpa using congrArg Subtype.val hc⟩
  obtain ⟨V, hV, hhV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hni
  exact ⟨V, fun c => hV ((integralClosure k F).algebraMap_mem c), hhV⟩

theorem AInfH1_lt {F : Type} [Field F] (V : ValuationSubring F) {y : F} (hy : y⁻¹ ∉ V) :
    V.valuation y < 1 := by
  rw [← V.valuation_le_one_iff, map_inv₀] at hy
  by_contra h
  exact hy (inv_le_one_of_one_le₀ (not_lt.1 h))

theorem AInfH1_const {k F : Type} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F)
    (hV : ∀ c : k, algebraMap k F c ∈ V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k F c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hV c)
  have h2 := (V.valuation_le_one_iff _).2 (hV c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.valuation (algebraMap k F c) ≠ 0 := by simp [hc]
  exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 hne)).1 h2)

end G
end PadicSections
