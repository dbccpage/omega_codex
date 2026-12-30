import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.KummerRelationBasic

noncomputable section

namespace PadicSections
namespace G

open B


theorem exists_eq_domCongr_add_smul_of_dvd {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] (l : ℕ) (β : HPlace k F ≃ HPlace k' F') (D : HDiv k F) (D' : HDiv k' F')
    (hdvd : ∀ P', (l : ℤ) ∣ D' P' - D (β.symm P')) :
    ∃ N, D' = Finsupp.domCongr β D + (l : ℤ) • N := by
  refine ⟨Finsupp.mapRange (fun x : ℤ => x / (l : ℤ)) (by simp) (D' - Finsupp.domCongr β D), ?_⟩
  ext P'
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, Finsupp.sub_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hdvd P')]
  ring

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_layerKummerRel_properties (hF : LayersAreFunFields) {p l : ℕ} {k L A k' L' A' : Type} [Field k] [Field L]
    [Algebra k L] [Field A] [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A']
    [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) (h : towerPairHypotheses p l k L A k' L' A' al)
    (hk : TowerKummerRelationProps al z z') (ha : TowerPlaceMatchingProps al z z' be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l)))
    (β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H))
    (hβ : ∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V)) :
    ∃ u₀ : ℕ, ¬ (l : ℤ) ∣ u₀ ∧
      (∀ f f', layerKummerRelPow al z z' H u₀ f f' → f ≠ 0 ∧ f' ≠ 0) ∧
      (∀ f : fixedLayer H, f ≠ 0 → ∃ f', layerKummerRelPow al z z' H u₀ f f') ∧
      (∀ f' : fixedLayer (partnerSubgroup₂ al H), f' ≠ 0 → ∃ f, layerKummerRelPow al z z' H u₀ f f') ∧
      (∀ f f' g g', layerKummerRelPow al z z' H u₀ f f' → layerKummerRelPow al z z' H u₀ g g' →
        layerKummerRelPow al z z' H u₀ (f * g) (f' * g')) ∧
      (∀ f f' (D : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H))
        (D' : HDiv (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))),
        layerKummerRelPow al z z' H u₀ f f' → IsDivOf _ _ f D → IsDivOf _ _ f' D' →
          ∃ N, D' = Finsupp.domCongr β D + (l : ℤ) • N) := by
  obtain ⟨hp, hl, hlp, hs1, hs2, -, -⟩ := h
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hz, hz', hKS⟩ := hk
  obtain ⟨-, -, hAu⟩ := ha
  obtain ⟨u, hu⟩ := hAu H hHo
  obtain ⟨htf, htb, hmulK, -, -, -⟩ := hKS H hHo 1
  have hHo' := isOpen_partnerSubgroup_of_isOpen al H hHo
  obtain ⟨hac1, hff1⟩ := hF p l k L A hp hl hlp hs1 H hHo
  obtain ⟨hac2, hff2⟩ := hF p l k' L' A' hp hl hlp hs2 (partnerSubgroup₂ al H) hHo'
  have hu0 : ¬ (l : ℤ) ∣ ((u : ZMod l).val : ℕ) := by
    intro h
    rw [Int.natCast_dvd_natCast] at h
    have h0 : (((u : ZMod l).val : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [ZMod.natCast_zmod_val] at h0
    exact u.ne_zero h0
  have hu0ne : (u : ZMod l).val ≠ 0 := by
    intro h; apply hu0; rw [h]; exact dvd_zero _
  refine ⟨(u : ZMod l).val, hu0, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' h
    obtain ⟨h1, h2, -⟩ := h
    refine ⟨fun e => by simp [e] at h1, fun e => by simp [e, zero_pow hu0ne] at h2⟩
  · intro f hf
    have hf0 : (f : maximalProLExtension k L A l) ≠ 0 := fun e =>
      hf (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm))
    obtain ⟨f'', hf''m, hR⟩ := htf f f.2 hf0
    have hf''0 : f'' ≠ 0 := hR.2.1
    set w := ((u⁻¹ : (ZMod l)ˣ) : ZMod l).val with hw
    have hmod : (w * (u : ZMod l).val) % l = 1 := by
      have h1 : ((w * (u : ZMod l).val : ℕ) : ZMod l) = 1 := by
        push_cast
        rw [hw, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact u.inv_mul
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_one] at this
    set q := (w * (u : ZMod l).val) / l with hq
    have hwu : w * (u : ZMod l).val = 1 + l * q := by
      have h := Nat.div_add_mod (w * (u : ZMod l).val) l
      rw [hmod, ← hq] at h
      rw [← h]
      ring
    refine ⟨(⟨f'', hf''m⟩ : fixedLayer (partnerSubgroup₂ al H)) ^ w, ?_⟩
    show TowerKummerRelation al z z' H 1 (f : maximalProLExtension k L A l)
      ((((⟨f'', hf''m⟩ : fixedLayer (partnerSubgroup₂ al H)) ^ w) ^ (u : ZMod l).val :
        fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l)
    have e : ((((⟨f'', hf''m⟩ : fixedLayer (partnerSubgroup₂ al H)) ^ w) ^ (u : ZMod l).val :
        fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) = f'' * (f'' ^ q) ^ l := by
      rw [← pow_mul, SubmonoidClass.coe_pow]
      show f'' ^ (w * (u : ZMod l).val) = _
      rw [hwu, pow_add, pow_one, ← pow_mul, mul_comm l q]
    rw [e]
    have h1 := layerKummerRelProperties_one al hz hz' hl H (f'' ^ q) (pow_mem hf''m q) (pow_ne_zero _ hf''0)
    have h2 := hmulK _ f.2 1 (one_mem _) _ hf''m _ (pow_mem (pow_mem hf''m q) l) hR h1
    rwa [mul_one] at h2
  · intro f' hf'
    have hF0 : ((f' ^ (u : ZMod l).val : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) ≠ 0 := by
      rw [SubmonoidClass.coe_pow]
      exact pow_ne_zero _ (fun e => hf' (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm)))
    obtain ⟨f, hfm, hR⟩ := htb _ (f' ^ (u : ZMod l).val).2 hF0
    exact ⟨⟨f, hfm⟩, hR⟩
  · intro f f' g g' h1 h2
    have h3 := hmulK _ f.2 _ g.2 _ (f' ^ (u : ZMod l).val).2 _ (g' ^ (u : ZMod l).val).2 h1 h2
    unfold layerKummerRelPow at *
    rw [mul_pow]
    exact h3
  · intro f f' D D' hR hD hD'
    have hdvd : ∀ P', (l : ℤ) ∣ D' P' - D (β.symm P') := by
      intro P'
      obtain ⟨W, hW⟩ := layerPlaceLiesUnder_holds p l k L A hp hl hlp hs1 H hHo (β.symm P')
      have hWP : liesOverLayerPlace (partnerSubgroup₂ al H) (be W) P' := by
        have := hβ W _ hW; rwa [β.apply_symm_apply] at this
      have := hac1
      have := hac2
      obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hff1 (β.symm P')
      obtain ⟨t', ht'⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hff2 P'
      have h4 := hu f (f' ^ (u : ZMod l).val) hR W (β.symm P') P' t t' (D (β.symm P'))
        (((u : ZMod l).val : ℤ) * D' P') hW hWP ht ht' (hD _ t ht) (by
          rw [map_pow, hD' P' t' ht', ← zpow_natCast, ← zpow_mul]
          congr 1
          ring)
      push_cast at h4
      rw [ZMod.natCast_zmod_val] at h4
      have h5 : ((D' P' : ℤ) : ZMod l) = ((D (β.symm P') : ℤ) : ZMod l) :=
        mul_left_cancel₀ u.ne_zero h4
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h5.symm
    exact exists_eq_domCongr_add_smul_of_dvd l β D D' hdvd

theorem layerKummerRelProperties_of (hF : LayersAreFunFields) : LayerKummerRelProperties := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be _ h hk _ ha H hHo β hβ
  exact exists_layerKummerRel_properties hF al z z' be h hk ha H hHo β hβ

end G
end PadicSections

end
