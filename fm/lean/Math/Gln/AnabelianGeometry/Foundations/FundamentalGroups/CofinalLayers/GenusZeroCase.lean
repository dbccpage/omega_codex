import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.GenusOneCase

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem genRigCofJ_four {α : Type} [DecidableEq α] (s : Finset α) (h : 4 ≤ s.card) :
    ∃ a b c d, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  have hc : 2 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, c, d, hb, hc', hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.1 hc
  rw [Finset.mem_erase] at hb hc' hd
  exact ⟨a, b, c, d, ha, hb.2, hc'.2, hd.2, hb.1.symm, hc'.1.symm, hd.1.symm, hbc, hbd, hcd⟩

theorem genRigCofJ_two4 (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S)
    (hl2 : l = 2) (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 4 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → genRigCofI_good R := by
  subst hl2
  letI := layerConstantAlgebra R
  intro S' hS' hs4 g hg
  classical
  haveI : IsAlgClosed k := hT.1
  have hl0 : ((2 : ℕ) : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨hFR, -⟩ := genRigCof_fun k L A 2 S hT R hR
  rcases Nat.lt_or_ge 0 g with hg1 | hg0
  · exact genRigCofI_g1 hK hT R hR S' hS' (by omega) g hg hg1
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ := genRigCofJ_four S' hs4
  obtain ⟨f, hf, hnp, D, hD, hcnt⟩ :=
    genRigCofH_four hT.2.1 hFR hl0 S' ha hb hc hd hab hac had hbc hbd hcd
  obtain ⟨H, hle, hHo, S'', hS'', g', hg', heq, hcard⟩ :=
    genRigCofE_step hK hT R hR S' hS' (by omega) g hg f hf hnp D hD
  rw [hcnt] at heq hcard
  push_cast at heq hcard
  refine genRigCofI_mono hle (genRigCofI_g1 hK hT H hHo S'' hS'' ?_ g' hg' ?_)
  · have : (1 : ℤ) ≤ S''.card := by rw [hcard]; omega
    exact_mod_cast this
  · have : (1 : ℤ) ≤ g' := by omega
    exact_mod_cast this

theorem genRigCofJ_g0 (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S)
    (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 3 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → genRigCofI_good R := by
  letI := layerConstantAlgebra R
  intro S' hS' hs3 g hg
  classical
  haveI : IsAlgClosed k := hT.1
  have hlp : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨hFR, -⟩ := genRigCof_fun k L A l S hT R hR
  rcases Nat.lt_or_ge 0 g with hg1 | hg0
  · exact genRigCofI_g1 hK hT R hR S' hS' (by omega) g hg hg1
  have hg00 : g = 0 := by omega
  by_cases hl2 : l = 2
  · by_cases hs4 : 4 ≤ S'.card
    · exact genRigCofJ_two4 hK hT hl2 R hR S' hS' hs4 g hg
    obtain ⟨a, b, hab⟩ : ∃ a b, a ∈ S' ∧ b ∈ S' ∧ a ≠ b := by
      obtain ⟨a, b, c, ha, hb, -, hab, -, -⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < S'.card)
      exact ⟨a, b, ha, hb, hab⟩
    obtain ⟨f, hf, hnp, D, hD, hcnt⟩ := genRigCofG_two hT.2.1 hFR hlp.two_le hl0 S' hab.1 hab.2.1 hab.2.2
    obtain ⟨H, hle, hHo, S'', hS'', g', hg', heq, hcard⟩ :=
      genRigCofE_step hK hT R hR S' hS' (by omega) g hg f hf hnp D hD
    rw [hcnt] at heq hcard
    have hs3' : S'.card = 3 := by omega
    rw [hs3'] at hcard
    have hl2z : (l : ℤ) = 2 := by exact_mod_cast hl2
    push_cast at hcard
    refine genRigCofI_mono hle (genRigCofJ_two4 hK hT hl2 H hHo S'' hS'' ?_ g' hg')
    have : (4 : ℤ) ≤ S''.card := by rw [hcard, hl2z]; norm_num
    exact_mod_cast this
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < S'.card)
    obtain ⟨f, hf, hnp, D, hD, hcnt⟩ :=
      genRigCofH_three hT.2.1 hFR hlp hl2 hl0 S' ha hb hc hab hac hbc
    obtain ⟨H, hle, hHo, S'', hS'', g', hg', heq, hcard⟩ :=
      genRigCofE_step hK hT R hR S' hS' (by omega) g hg f hf hnp D hD
    rw [hcnt, hg00] at heq
    rw [hcnt] at hcard
    have hl3 : 3 ≤ l := by have := hlp.two_le; omega
    push_cast at heq hcard
    have hsc : (3 : ℤ) ≤ S'.card := by exact_mod_cast hs3
    refine genRigCofI_mono hle (genRigCofI_g1 hK hT H hHo S'' hS'' ?_ g' hg' ?_)
    · have : (1 : ℤ) ≤ S''.card := by
        rw [hcard]
        have : (3 : ℤ) * l ≤ (l : ℤ) * S'.card := by nlinarith
        omega
      exact_mod_cast this
    · have : (1 : ℤ) ≤ g' := by
        have : (3 : ℤ) ≤ l := by exact_mod_cast hl3
        omega
      exact_mod_cast this



theorem genRigCof_top (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S) :
    genRigCofI_good (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) := by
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
      refine genRigCofJ_g0 hK hT ⊤ hR hfin.toFinset hS' ?_ 0 hgT
      rw [hc]; push_cast at hchi; omega
    · refine genRigCofI_g1 hK hT ⊤ hR hfin.toFinset hS' ?_ g hgT h1
      rw [hc]; have : g = 1 := by omega
      subst this; push_cast at hchi; omega
  · exact genRigCofI_g2 ⊤ hR g hgT h2

end G
end PadicSections

end
