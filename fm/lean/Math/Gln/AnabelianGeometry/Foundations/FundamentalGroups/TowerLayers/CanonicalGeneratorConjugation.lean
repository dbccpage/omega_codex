import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.ValuationTransport

noncomputable section

namespace PadicSections
namespace G

open B

theorem twCanConj : CanonicalGeneratorConj := by
  intro k L A _ _ _ _ _ l S _ z _ W W' g si hg hcan
  obtain ⟨hst, hc⟩ := hcan
  have hinv : ∀ a, g⁻¹ a = g.symm a := fun a => rfl
  have hW : ∀ x, x ∈ W'.1 ↔ g.symm.toRingEquiv x ∈ W.1 := fun x => hg x
  refine ⟨?_, ?_⟩
  · intro a
    show g (si (g⁻¹ a)) ∈ W'.1 ↔ a ∈ W'.1
    rw [hg, hg, hinv, AlgEquiv.symm_apply_apply]
    exact hst _
  · intro V hV t ht a m y hy hu
    have hV' : W.1.comap (algebraMap L _) = V.1 := by
      rw [← hV]
      ext x
      simp only [ValuationSubring.mem_comap]
      rw [hg, AlgEquiv.commutes]
    have hy' : g.symm y ≠ 0 := by simpa using hy
    have hu' := (valuation_eq_one_lt_one_iff_of_ringEquiv W.1 W'.1 g.symm.toRingEquiv hW _).1.1 hu
    have key := hc V hV' t ht a m (g.symm y) hy' (by simpa [map_zpow₀] using hu')
    refine (valuation_eq_one_lt_one_iff_of_ringEquiv W.1 W'.1 g.symm.toRingEquiv hW _).2.2 ?_
    simpa [map_zpow₀, hinv] using key

end G
end PadicSections

end
