import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.PlacesOverPoints

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

theorem cover_iso_holds : lineCoverTowerIso := by
  intro l k k1 _ _ hk hl hl0 th n n1 b b1 _ _ z ht h1 h2
  haveI : IsAlgClosed k := hk
  obtain ⟨Th, hTh⟩ := exists_towerEquiv_coe_eq l hl hl0 b b1 th z ht h1 h2
  have hφ : ∀ y : RatFunc k1, Th (algebraMap (RatFunc k1) (MarkedLineTower l b1) y) = ratFuncToTower l b th z ht y := by
    intro y
    apply Subtype.ext
    rw [hTh]
    exact closureIso_hA l b th z ht y
  have hc : CompatibleAutomorphismTransport.Compat (ratFuncEquivFixedField l b th z ht) Th := fun y => hφ y
  have hC : ∀ c : k1, Th (cM l b1 c) = cM l b (th c) := fun c =>
    (hφ (algebraMap k1 (RatFunc k1) c)).trans (RingHom.congr_fun (ratFuncToTower_C l b th z ht) c)
  have hX : Th (tM l b1) = z := (hφ RatFunc.X).trans (ratFuncToTower_X l b th z ht)
  exact ⟨Th, hC, hX, coverConjEquiv l b b1 th z ht Th hc, fun σ x => coverConjEquiv_apply l b b1 th z ht Th hc σ x,
    fun W' j => overPt_iff_hasValue_comap l b b1 th z ht Th hφ W' j,
    fun W' W hW => ⟨twOverSet_iff_of_eq_comap l b b1 th z ht Th hφ h1 h2 W' W hW,
      coverConjEquiv_stab l b b1 th z ht Th hc W' W hW⟩⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
