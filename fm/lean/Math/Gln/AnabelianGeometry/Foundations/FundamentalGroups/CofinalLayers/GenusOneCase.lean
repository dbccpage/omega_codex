import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.TowerHypotheses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.BottomLayer
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem genRigCof_genusUp (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (hS : genRigCofHyp k L A l S)
    (H H' : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (hle : H' ≤ H)
    (hH' : IsOpen (H' : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    letI := layerConstantAlgebra H'
    GenusGeTwo k (towerLayerField H) → GenusGeTwo k (towerLayerField H') := by
  have hB : twBase k L A l := ⟨hS.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.1⟩
  obtain ⟨-, hC, -, hP⟩ := galois_towerGroup_isProL k L A l S hB
  have hl : l.Prime := hS.2.2.2.2.2.1
  intro hG
  exact ptTwGenusUpA_ind hl hP H (fun K => @GenusGeTwo k (towerLayerField K) _ _ (layerConstantAlgebra K)) hG
    (fun R K hR hK hKR _ hnor hidx hPR => by
      obtain ⟨y, hy, hfix, hyl, hne⟩ := genRigCofD_y hS R K hK hR hKR hnor hidx
      exact genRigCofC_step hS R K hR hK hKR y hy hfix hyl hne hPR) H' hH' hle


variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem genRigCofE_step (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S)
    (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 1 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → ∀ f ∈ twU k (towerLayerField R) S' l, f ∉ twPow (towerLayerField R) l →
    ∀ D : HDiv k (towerLayerField R), IsDivOf k (towerLayerField R) (f : towerLayerField R) D →
    ∃ H : Subgroup (towerGaloisGroup₂ k L A l S), H ≤ R ∧ IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) ∧
      (letI := layerConstantAlgebra H
       ∃ S'' : Finset (HPlace k (towerLayerField H)), (∀ V, V ∈ S'' ↔ V ∈ layerPlaces₂ H) ∧
        ∃ g' : ℕ, IsGenus k (towerLayerField H) (g' : ℤ) ∧
          2 * (g' : ℤ) - 2 = (l : ℤ) * (2 * g - 2) +
            ((l : ℤ) - 1) * ((S'.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) ∧
          (S''.card : ℤ) = (l : ℤ) * S'.card -
            ((l : ℤ) - 1) * ((S'.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ)) := by
  letI := layerConstantAlgebra R
  intro S' hS' hs1 g hg f hf hfp D hD
  have hb := genRigCofA_base hT
  have hk : IsAlgClosed k := hT.1
  have hlp : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hlp hl0
  have hfU : f ∈ twUSet k (towerLayerField R) (layerPlaces₂ R) (l ^ 1) := by
    obtain ⟨E, hE, hn⟩ := hf
    exact ⟨E, hE, fun V hV => by rw [pow_one]; exact hn V (fun h => hV ((hS' V).1 h))⟩
  obtain ⟨y, hy⟩ := (hK k L A l S hb z hz R hR 1).1 f hfU
  set H := ptTwBigB_H R y with hHdef
  have hle : H ≤ R := ptTwBigB_le R hR y
  have hHo : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) := ptTwBigB_open R hR y
  obtain ⟨hFR, -⟩ := genRigCof_fun k L A l S hT R hR
  obtain ⟨-, g', hg', -⟩ := genRigCof_fun k L A l S hT H hHo
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldConstAlgebra H
  haveI := isScalarTower_constants_layers₂ hle
  have hyp : twHyp k (towerLayerField R) g l := ⟨hk, hFR, hg, hlp.one_lt.le, hl0⟩
  have hy' : ptTwBigC_y R y ^ l = algebraMap (towerLayerField R) (layerField H) (f : towerLayerField R) := by
    apply ptTwBigC_val_inj
    rw [map_pow]
    show y ^ l = ((f : towerLayerField R) : twT k L A l S)
    rw [← hy, pow_one]
  obtain ⟨-, hgen, hcount⟩ := kummerCoverHurwitzFormula_holds k (towerLayerField R) S' g l hyp hlp f hf hfp D hD (layerField H)
    (ptTwBigC_y R y) hy' (ptTwBigC_adj R hR y)
  have hset : {W : HPlace k (layerField H) | twOverS k (towerLayerField R) S' (layerField H) W.1} =
      (letI := layerConstantAlgebra H; (layerPlaces₂ H : Set (HPlace k (towerLayerField H)))) :=
    Set.ext fun W => ptTwBigD_over hle S' hS' W
  rw [hset] at hcount
  set r := ((S'.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) with hr
  have hrs : r ≤ (S'.card : ℤ) := by
    rw [hr]; exact_mod_cast Finset.card_filter_le _ _
  have hl1 : (1 : ℤ) ≤ (l : ℤ) - 1 := by have := hlp.two_le; omega
  have hpos : 0 < (letI := layerConstantAlgebra H; (layerPlaces₂ H : Set (HPlace k (towerLayerField H)))).ncard := by
    have : (0 : ℤ) < (l : ℤ) * S'.card - ((l : ℤ) - 1) * r := by
      have h1 : ((l : ℤ) - 1) * r ≤ ((l : ℤ) - 1) * S'.card :=
        mul_le_mul_of_nonneg_left hrs (by omega)
      have h2 : (1 : ℤ) ≤ S'.card := by exact_mod_cast hs1
      nlinarith
    rw [← hcount] at this
    exact_mod_cast this
  letI := layerConstantAlgebra H
  have hfin := Set.finite_of_ncard_pos hpos
  refine ⟨H, hle, hHo, hfin.toFinset, fun V => Set.Finite.mem_toFinset hfin, g', hg',
    hgen g' hg', ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  exact hcount



def genRigCofI_good {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S)) : Prop :=
  ∃ H ≤ R, IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) ∧ (letI := layerConstantAlgebra H; GenusGeTwo k (towerLayerField H))

theorem genRigCofI_mono {S : Set (HPlace k L)} {R R' : Subgroup (towerGaloisGroup₂ k L A l S)} (h : R' ≤ R)
    (hg : genRigCofI_good R') : genRigCofI_good R := by
  obtain ⟨H, hH, ho, hG⟩ := hg
  exact ⟨H, hH.trans h, ho, hG⟩

theorem genRigCofI_g2 {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → 2 ≤ g → genRigCofI_good R := by
  letI := layerConstantAlgebra R
  intro g hg h2
  exact ⟨R, le_rfl, hR, (genusGeTwo_iff (K := k) (F := towerLayerField R) hg).2 (by exact_mod_cast h2)⟩

theorem genRigCofI_s2 (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S)
    (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 2 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → 1 ≤ g → genRigCofI_good R := by
  letI := layerConstantAlgebra R
  intro S' hS' hs2 g hg hg1
  haveI : IsAlgClosed k := hT.1
  have hlp : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨hFR, -⟩ := genRigCof_fun k L A l S hT R hR
  obtain ⟨V₁, h₁, V₂, h₂, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < S'.card)
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := genRigCofG_two hT.2.1 hFR hlp.two_le hl0 S' h₁ h₂ h12
  obtain ⟨H, hle, hHo, S'', -, g', hg', heq, -⟩ :=
    genRigCofE_step hK hT R hR S' hS' (by omega) g hg f hf hnp D hD
  rw [hc] at heq
  refine ⟨H, hle, hHo, ?_⟩
  letI := layerConstantAlgebra H
  refine (genusGeTwo_iff (K := k) (F := towerLayerField H) hg').2 ?_
  have := hlp.two_le
  have h1 : (0 : ℤ) ≤ (l : ℤ) * (2 * g - 2) := mul_nonneg (by omega) (by omega)
  push_cast at heq
  nlinarith

theorem genRigCofI_g1 (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : genRigCofHyp k L A l S)
    (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 1 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → 1 ≤ g → genRigCofI_good R := by
  letI := layerConstantAlgebra R
  intro S' hS' hs1 g hg hg1
  by_cases hs2 : 2 ≤ S'.card
  · exact genRigCofI_s2 hK hT R hR S' hS' hs2 g hg hg1
  haveI : IsAlgClosed k := hT.1
  have hlp : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨hFR, -⟩ := genRigCof_fun k L A l S hT R hR
  obtain ⟨f, hf, hnp, D, hD, hc⟩ := genRigCofF_unr hT.2.1 hFR hlp.two_le hl0 hlp g hg hg1 S'
  obtain ⟨H, hle, hHo, S'', hS'', g', hg', heq, hcard⟩ :=
    genRigCofE_step hK hT R hR S' hS' hs1 g hg f hf hnp D hD
  rw [hc, Finset.card_empty] at heq hcard
  have := hlp.two_le
  have hs' : S'.card = 1 := by omega
  rw [hs'] at hcard
  push_cast at heq hcard
  refine genRigCofI_mono hle (genRigCofI_s2 hK hT H hHo S'' hS'' ?_ g' hg' ?_)
  · have : (2 : ℤ) ≤ S''.card := by rw [hcard]; push_cast; omega
    exact_mod_cast this
  · have h1 : (0 : ℤ) ≤ (l : ℤ) * (2 * g - 2) := mul_nonneg (by omega) (by omega)
    have : (1 : ℤ) ≤ g' := by nlinarith
    exact_mod_cast this

end G
end PadicSections

end
