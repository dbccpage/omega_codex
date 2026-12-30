import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.KummerStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.ThreeFourRamifiedPlaces

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def ptTwBigI_good {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S)) : Prop :=
  ∃ H ≤ R, IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) ∧ (letI := layerConstantAlgebra H; GenusGeTwo k (towerLayerField H))

theorem ptTwBigI_mono {S : Set (HPlace k L)} {R R' : Subgroup (towerGaloisGroup₂ k L A l S)} (h : R' ≤ R)
    (hg : ptTwBigI_good R') : ptTwBigI_good R := by
  obtain ⟨H, hH, ho, hG⟩ := hg
  exact ⟨H, hH.trans h, ho, hG⟩

theorem ptTwBigI_g2 {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → 2 ≤ g → ptTwBigI_good R := by
  letI := layerConstantAlgebra R
  intro g hg h2
  exact ⟨R, le_rfl, hR, (genusGeTwo_iff (K := k) (F := towerLayerField R) hg).2 (by exact_mod_cast h2)⟩

theorem ptTwBigI_s2 (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : twTowHyp k L A l S)
    (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 2 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → 1 ≤ g → ptTwBigI_good R := by
  letI := layerConstantAlgebra R
  intro S' hS' hs2 g hg hg1
  haveI : IsAlgClosed k := hT.1
  have hlp : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨hFR, -⟩ := ptFun_holds k L A l S hT R hR
  obtain ⟨V₁, h₁, V₂, h₂, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < S'.card)
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := ptTwBigG_two hT.2.1 hFR hlp.two_le hl0 S' h₁ h₂ h12
  obtain ⟨H, hle, hHo, S'', -, g', hg', heq, -⟩ :=
    ptTwBigE_step hK hT R hR S' hS' (by omega) g hg f hf hnp D hD
  rw [hc] at heq
  refine ⟨H, hle, hHo, ?_⟩
  letI := layerConstantAlgebra H
  refine (genusGeTwo_iff (K := k) (F := towerLayerField H) hg').2 ?_
  have := hlp.two_le
  have h1 : (0 : ℤ) ≤ (l : ℤ) * (2 * g - 2) := mul_nonneg (by omega) (by omega)
  push_cast at heq
  nlinarith

theorem ptTwBigI_g1 (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : twTowHyp k L A l S)
    (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 1 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → 1 ≤ g → ptTwBigI_good R := by
  letI := layerConstantAlgebra R
  intro S' hS' hs1 g hg hg1
  by_cases hs2 : 2 ≤ S'.card
  · exact ptTwBigI_s2 hK hT R hR S' hS' hs2 g hg hg1
  haveI : IsAlgClosed k := hT.1
  have hlp : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨hFR, -⟩ := ptFun_holds k L A l S hT R hR
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := ptTwBigF_unr hT.2.1 hFR hlp.two_le hl0 g hg hg1 S'
  obtain ⟨H, hle, hHo, S'', hS'', g', hg', heq, hcard⟩ :=
    ptTwBigE_step hK hT R hR S' hS' hs1 g hg f hf hnp D hD
  rw [hc, Finset.card_empty] at heq hcard
  have := hlp.two_le
  have hs' : S'.card = 1 := by omega
  rw [hs'] at hcard
  push_cast at heq hcard
  refine ptTwBigI_mono hle (ptTwBigI_s2 hK hT H hHo S'' hS'' ?_ g' hg' ?_)
  · have : (2 : ℤ) ≤ S''.card := by rw [hcard]; push_cast; omega
    exact_mod_cast this
  · have h1 : (0 : ℤ) ≤ (l : ℤ) * (2 * g - 2) := mul_nonneg (by omega) (by omega)
    have : (1 : ℤ) ≤ g' := by nlinarith
    exact_mod_cast this

end G
end PadicSections

end
