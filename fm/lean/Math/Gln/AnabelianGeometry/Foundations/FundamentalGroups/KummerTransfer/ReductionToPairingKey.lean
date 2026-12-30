import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.PairingVanishingKey

noncomputable section

namespace PadicSections
namespace G

open B

theorem universalTransfer_of_kummer_of_unramified_of_pairing (hK : TowerKummerTheory) (hU : KummerUnramifiedIffDivisorDivisible) (hP : KummerTransferPairingCriterion) :
    NormCorestrictionKeyStatement := by
  intro k L A _ _ _ _ _ l S hT z hz r Wc c hWc hWu hci H hH ψ hψ hyp
  have hl : l.Prime := hT.2.2.2.2.2.1
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI : Fact l.Prime := ⟨hl⟩
  haveI := hT.1
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hl, hT.2.2.2.2.2.2.1⟩
  have hlk : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  letI := layerConstantAlgebra H
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hT.1 hT.2.2.1 H hH
  have hBH := PadicSections.V.CBaseT_base k (towerLayerField H) hFH
  have hUH := hBH.2.1
  have ne0 : ∀ a : towerLayerField H, a ≠ 0 → (a : twT k L A l S) ≠ 0 := fun a ha h => ha (Subtype.ext h)
  have hur1 : UnramifiedCharacterTransfer.ur c H (1 : H →* Multiplicative (ZMod l)) := by
    intro i w; unfold sdEval; split_ifs <;> rfl
  have hk1 : IsOpen (((1 : H →* Multiplicative (ZMod l)).ker : Subgroup H) : Set H) := by
    rw [MonoidHom.ker_one]; exact isOpen_univ
  have hψo : IsOpen (ψ.ker : Set H) := by
    obtain ⟨H₁, h1, hsub, hfi, χ, hχo, -, hcor⟩ := hyp 1 hk1 hur1
    rw [← hcor]
    have hopen : IsOpen ((H₁.subgroupOf H : Subgroup H) : Set H) := by rw [hsub]; exact hk1
    have hc : Continuous fun x : H₁.subgroupOf H => (Subgroup.subgroupOfEquivOfLe h1 x : H₁) :=
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact UnramifiedCharacterTransfer.transfer_open _ hopen _ (hχo.preimage hc)
  by_contra hne
  obtain ⟨g, hgU, hgrel⟩ := KummerCharacterModPrime.kex hK hB hz H hH ψ hψo
  obtain ⟨Dg, hDg, -⟩ := id hgU
  have hdg := (hU k L A l S hT z hz r Wc c hWc hWu hci H hH g hgU ψ hgrel Dg hDg).1 hψ
  obtain ⟨Dg', hDg'⟩ := KummerWeilPairingTransfer.exists_nsmul_eq_of_forall_dvd l Dg hdg
  rw [← hDg'] at hDg
  have hg0 : (g : towerLayerField H) ≠ 0 := g.ne_zero
  have hDg0 := KummerWeilPairingTransfer.deg0 hFH hl.ne_zero Dg' _ hg0 hDg
  set x : PicardZero k (towerLayerField H) := PadicSections.V.DegreeZeroClass ⟨Dg', hDg0⟩ with hxdef
  have hlx : l • x = 0 := KummerWeilPairingTransfer.cl_tors l _ ⟨_, hg0, hDg⟩
  have hgroot := KummerCharacterModPrime.root_of_unity_mem_constants hK hB hz H hH g hgU
  have hx0 : x ≠ 0 := by
    intro hx
    obtain ⟨u, hu0, hu⟩ := (KummerWeilPairingTransfer.cl_zero _).1 hx
    have h1 : IsDivOf k (towerLayerField H) ((g : towerLayerField H) / u ^ l) 0 := by
      have := PadicSections.V.isDivOf_div_sub₄ hDg (PadicSections.V.isDivOf_pow_nsmul₁₂ hu l)
      rwa [sub_self] at this
    obtain ⟨a, ha⟩ := PadicSections.V.exists_eq_const_of_isDivOf_zero hBH.2.2.2.1 h1
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hl.pos
    have hgu : (g : towerLayerField H) = (algebraMap k (towerLayerField H) b * u) ^ l := by
      rw [mul_pow, ← map_pow, hb, ← ha, div_mul_cancel₀ _ (pow_ne_zero _ hu0)]
    have hw0 : algebraMap k (towerLayerField H) b * u ≠ 0 := by
      intro h0; rw [h0, zero_pow hl.ne_zero] at hgu; exact hg0 hgu
    have hpow : g ∈ twPow (towerLayerField H) l := ⟨Units.mk0 _ hw0, Units.ext (by simp [hgu])⟩
    have h1rel := (KummerCharacterModPrime.ktriv hK hB hz H hH g hgU).2 hpow
    exact hne (KummerCharacterUniqueness.rel_unique hz H _ _ _ hgrel h1rel hgroot (ne0 _ hg0))
  obtain ⟨e, hIs, hPr⟩ := PadicSections.K.ClPair_main k (towerLayerField H) hFH l hl.one_lt.le hlk
  obtain ⟨y, hly, hxy⟩ := PadicSections.V.CPPerfG_main PadicSections.V.CBaseT_base PadicSections.K.ClPerf_main
    PadicSections.K.ClTorDivP_main PadicSections.K.moving_lemma_curve PadicSections.K.ClPair_main PadicSections.K.ClLev_main k (towerLayerField H)
    (Or.inr hT.2.1) hFH l hl.one_lt.le hlk e hIs x hlx hx0
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hP0 : l • (D0 : HDiv k (towerLayerField H)) ∈ Prin k (towerLayerField H) := by
    have h0 : ((l • D0 : DegreeZeroDivisors k (towerLayerField H)) : PicardZero k (towerLayerField H)) = 0 := by
      rw [QuotientAddGroup.mk_nsmul]; exact hly
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    rwa [AddSubgroup.coe_nsmul] at h0
  obtain ⟨f0, hf00, hf0D⟩ := hP0
  have hnp : ∀ u : towerLayerField H, u ^ l ≠ f0 := by
    intro u hu
    have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hl.ne_zero] at hu; exact hf00 hu.symm
    obtain ⟨G, hG⟩ := hBH.2.2.1 u hu0
    have h2 := PadicSections.K.ClPerfGenA_uniq hUH f0 _ _ (hu ▸ PadicSections.V.isDivOf_pow_nsmul₁₂ hG l) hf0D
    have h3 := KummerWeilPairingTransfer.smul_inj hl.ne_zero h2
    apply hxy
    have : (QuotientAddGroup.mk D0 : PicardZero k (towerLayerField H)) = 0 :=
      (KummerWeilPairingTransfer.cl_zero D0).2 (h3 ▸ ⟨u, hu0, hG⟩)
    rw [this]
    exact KummerWeilPairingTransfer.pair_zero e hPr x hlx hl.ne_zero
  have hf0U : Units.mk0 f0 hf00 ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l :=
    ⟨_, hf0D, fun V _ => ⟨(D0 : HDiv k (towerLayerField H)) V, by simp⟩⟩
  obtain ⟨ch0, hch0o, hch0r⟩ := KummerCharacterModPrime.kummer_characters_open_subgroup hK hB hz H hH _ hf0U
  have hch0u := (hU k L A l S hT z hz r Wc c hWc hWu hci H hH _ hf0U ch0 hch0r _ hf0D).2
    (fun V => ⟨(D0 : HDiv k (towerLayerField H)) V, by simp⟩)
  obtain ⟨H₁, h1, hsub, hfi, χ, hχo, hχu, hcor⟩ := hyp ch0 hch0o hch0u
  have hH₁ : IsOpen (H₁ : Set (towerGaloisGroup₂ k L A l S)) := by
    have he : (H₁ : Set (towerGaloisGroup₂ k L A l S)) = Subtype.val '' ((H₁.subgroupOf H : Subgroup H) : Set H) := by
      ext x
      constructor
      · intro hx; exact ⟨⟨x, h1 hx⟩, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    rw [he, hsub]
    exact hH.isOpenMap_subtype_val _ hch0o
  letI := layerConstantAlgebra H₁
  obtain ⟨h, hhU, hhrel⟩ := KummerCharacterModPrime.kex hK hB hz H₁ hH₁ χ hχo
  obtain ⟨Dh, hDh, -⟩ := id hhU
  have hdh := (hU k L A l S hT z hz r Wc c hWc hWu hci H₁ hH₁ h hhU χ hhrel Dh hDh).1 hχu
  obtain ⟨Dh', hDh'⟩ := KummerWeilPairingTransfer.exists_nsmul_eq_of_forall_dvd l Dh hdh
  rw [← hDh'] at hDh
  obtain ⟨n, E, hn0, hnE, hnrel, hpair⟩ := hP k L A l S hT z hz H hH f0 D0 hf00 hf0D hnp ch0
    hch0r H₁ h1 hsub hfi h Dh' h.ne_zero hDh χ hhrel
  rw [hcor] at hnrel
  have hq := KummerCharacterUniqueness.rel_quot H hz n g ψ hnrel hgrel hgroot (ne0 _ hg0) hl.ne_zero
  have hqD : IsDivOf k (towerLayerField H) (n / (g : towerLayerField H)) (l • ((E : HDiv k (towerLayerField H)) - Dg')) := by
    rw [smul_sub]; exact PadicSections.V.isDivOf_div_sub₄ hnE hDg
  have hq0 : n / (g : towerLayerField H) ≠ 0 := div_ne_zero hn0 hg0
  have hqU : Units.mk0 _ hq0 ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l :=
    ⟨_, hqD, fun V _ => ⟨((E : HDiv k (towerLayerField H)) - Dg') V, by simp⟩⟩
  obtain ⟨w, hw⟩ := (KummerCharacterModPrime.ktriv hK hB hz H hH _ hqU).1 hq
  have hw' : (w : towerLayerField H) ^ l = n / (g : towerLayerField H) := congrArg Units.val hw
  obtain ⟨Wd, hWd⟩ := hBH.2.2.1 (w : towerLayerField H) w.ne_zero
  have h4 := PadicSections.K.ClPerfGenA_uniq hUH _ _ _ (hw' ▸ PadicSections.V.isDivOf_pow_nsmul₁₂ hWd l) hqD
  have h5 := KummerWeilPairingTransfer.smul_inj hl.ne_zero h4
  have hxE : x = PadicSections.V.DegreeZeroClass E := KummerWeilPairingTransfer.cl_eq _ _ (h5 ▸ ⟨_, w.ne_zero, hWd⟩)
  exact hxy (by rw [hxE]; exact hpair e hIs)

end G
end PadicSections

end
