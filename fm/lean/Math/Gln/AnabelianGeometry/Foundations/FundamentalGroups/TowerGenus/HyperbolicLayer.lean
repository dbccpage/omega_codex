import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.BottomLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.GenusAscends

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem ptTwBig_top (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : twTowHyp k L A l S) :
    ptTwBigI_good (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) := by
  haveI : IsAlgClosed k := hT.1
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base k L hT.2.2.1
  have hS : twHypS S := hT.2.2.2.2.2.2.2
  have hchi := hS.2 g hg
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  have hfin : (layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))).Finite := by
    rw [ptTwBigK_set]; exact hS.1.image _
  have hcard : (layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))).ncard = S.ncard := by
    rw [ptTwBigK_set]; exact Set.ncard_image_of_injective _ (ptTwBigK_inj S)
  have hS' : ∀ V, V ∈ hfin.toFinset ↔ V ∈ layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) :=
    fun V => Set.Finite.mem_toFinset hfin
  have hc : hfin.toFinset.card = S.ncard := by rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
  have hgT := ptTwBigK_genus (A := A) (l := l) S hg
  have hR : IsOpen ((⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) : Set (towerGaloisGroup₂ k L A l S)) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  rcases Nat.lt_or_ge g 2 with h2 | h2
  · rcases Nat.lt_or_ge g 1 with h1 | h1
    · have hg0 : g = 0 := by omega
      subst hg0
      refine ptTwBigJ_g0 hK hT ⊤ hR hfin.toFinset hS' ?_ 0 hgT
      rw [hc]; push_cast at hchi; omega
    · refine ptTwBigI_g1 hK hT ⊤ hR hfin.toFinset hS' ?_ g hgT h1
      rw [hc]; have : g = 1 := by omega
      subst this; push_cast at hchi; omega
  · exact ptTwBigI_g2 ⊤ hR g hgT h2

theorem twBig_of (hK : TowerKummerTheory) : ExistsNormalLayerGenusTwoLe := by
  intro k L A _ _ _ _ _ l S hT H hH
  obtain ⟨H₀, -, hH₀o, hG⟩ := ptTwBig_top hK hT
  obtain ⟨N, hNH, hNH₀, hNn, hNo⟩ := ptTwBigA_core hT H H₀ hH hH₀o
  exact ⟨N, hNH, hNn, hNo, ptTwGenusUp_holds k L A l S hT H₀ N hH₀o hNH₀ hNo hG⟩

end G
end PadicSections

end
