import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushingCusps.CuspLifting
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem inertiaOverSetMovesLowerTower_comapL {L A : Type} [Field L] [Field A] [Algebra L A]
    {T T' : IntermediateField L A} (h : T ≤ T') (W' : ValuationSubring T') :
    (W'.comap (IntermediateField.inclusion h).toRingHom).comap (algebraMap L T) =
      W'.comap (algebraMap L T') := by
  ext a
  simp only [ValuationSubring.mem_comap]
  show (IntermediateField.inclusion h) (algebraMap L T a) ∈ W' ↔ _
  rw [AlgHom.commutes]

theorem inertiaOverSetMovesLowerTower_top {K K' : Type} [Field K] [Field K'] (f : K →+* K') :
    (⊤ : ValuationSubring K').comap f = ⊤ := by
  ext a; simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top]

theorem inertiaOverSetMovesLowerTower_ne {G : Type} [Group G] (H : Subgroup G) (hH : H ≠ ⊥) :
    ∃ g ∈ H, g ≠ 1 := by
  obtain ⟨⟨g, hg⟩, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hH
  exact ⟨g, hg, fun h => hg1 (Subtype.ext h)⟩

theorem inertiaOverSetMovesLowerTower_gen {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {T T' : IntermediateField L A} (hle : T ≤ T')
    (W' : ValuationSubring T') (hk : ∀ c : k, algebraMap L T' (algebraMap k L c) ∈ W')
    (V : HPlace k L) (hWV : W'.comap (algebraMap L _) = V.1) :
    (W'.comap (IntermediateField.inclusion hle).toRingHom) ≠ ⊤ ∧
    (∀ c : k, algebraMap L T (algebraMap k L c) ∈
      W'.comap (IntermediateField.inclusion hle).toRingHom) ∧
    (W'.comap (IntermediateField.inclusion hle).toRingHom).comap (algebraMap L T) = V.1 ∧
      ∀ (y : T) (y' : T'), (y' : A) = (y : A) →
        (y' ∈ W' ↔ y ∈ W'.comap (IntermediateField.inclusion hle).toRingHom) := by
  have hc := inertiaOverSetMovesLowerTower_comapL hle W'
  rw [hWV] at hc
  refine ⟨fun h => V.2.2 ?_, fun c => ?_, hc, fun y y' hy => ?_⟩
  · rw [← hc, h, inertiaOverSetMovesLowerTower_top]
  · rw [ValuationSubring.mem_comap]
    have := (IntermediateField.inclusion hle).commutes (algebraMap k L c)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this]
    exact hk c
  · have : IntermediateField.inclusion hle y = y' :=
      Subtype.ext ((IntermediateField.coe_inclusion hle y).trans hy.symm)
    rw [ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this]


theorem inertiaOverSetMovesLowerTower_main (hSep : InertiaGroupsSeparated) : InertiaOverSetMovesLowerTower := by
  intro k L A _ _ _ _ _ l S z hT hz W' hW'
  have hb : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  have hsub : S ⊆ insert z S := Set.subset_insert z S
  have hle := proLTower_mono_places k L A l S (insert z S) hsub
  obtain ⟨V, hV, hWV⟩ := hW'
  obtain ⟨h1, h2, h3, h4⟩ := inertiaOverSetMovesLowerTower_gen hle W'.1 W'.2.2 V hWV
  let W : towerPlace k L A l S := ⟨_, h1, h2⟩
  obtain ⟨g, hg, hg1⟩ := inertiaOverSetMovesLowerTower_ne _ ((hSep k L A l S hT).1 W ⟨V, hV, h3⟩)
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ y := by
    by_contra h
    push Not at h
    exact hg1 (AlgEquiv.ext h)
  obtain ⟨g', hg', hgg⟩ := inertiaRestrictionSurjective_holds k L A l S (insert z S) hb hsub W W' h4 g hg
  refine ⟨g', hg', y, fun y' hy' heq => hy (Subtype.ext ?_)⟩
  rw [← hgg y y' hy', heq, hy']

end G
end PadicSections
