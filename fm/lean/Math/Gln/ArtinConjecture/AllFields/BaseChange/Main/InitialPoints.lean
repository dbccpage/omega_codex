import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.Link
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.Faithful
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.RegularityLemmas.Regular
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ArcLemmas.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ArcLemmas.TestPoints
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ArcLemmas.Regular
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {N n : ℕ}
  {𝔰 : Ideal (S.𝔸 O N)}

theorem finite_quots (𝔰 : Ideal (S.𝔸 O N)) : (quots S 𝔰).Finite := ArtinAllFieldsProofs.RatioQuotientCollision.finite_quots 𝔰
theorem ratios_mem_quots {i j : Fin N} (h : i ≠ j) : S.ratios 𝔰 i j ∈ quots S 𝔰 := ArtinAllFieldsProofs.RatioQuotientCollision.ratios_mem_quots h
theorem ratios_free (hS : S.Full) (h : S.IsSeedPt 𝔰) {i j : Fin N} (ne : i ≠ j) :
    IsPlain S (S.ratios 𝔰 i j) ∧ ∀ w ∈ S, ¬ S.Collides (S.ratios 𝔰 i j) w := ArtinAllFieldsProofs.RatioQuotientCollision.ratios_free hS h ne
theorem quots_free (hS : S.Full) (h : S.IsSeedPt 𝔰) (hr : S.IsRegularPt 𝔰) {𝔭} (h𝔭 : 𝔭 ∈ quots S 𝔰) :
    IsPlain S 𝔭 ∧ ∀ w ∈ S, ¬ S.Collides 𝔭 w := ArtinAllFieldsProofs.RatioQuotientCollision.quots_free hS h hr h𝔭

theorem exists_general (h : S.IsSeedPt 𝔰) : ∃ 𝔱 ≤ 𝔰, Minimal S.IsSeedPt 𝔱 := ArtinAllFieldsProofs.RatioQuotientCollision.exists_general h
theorem general_link (hS : S.HasSplitArtinAndInjectiveUnits) (h : Minimal S.IsSeedPt 𝔰) {i j} (lt : i < j) (hz : S.zeta ∈ S.ratios 𝔰 i j) :
    Minimal S.IsLink (S.ratios 𝔰 i j) := ArtinAllFieldsProofs.RatioQuotientCollision.general_link hS h lt hz
theorem general_faithful (hS : S.HasSplitArtinAndInjectiveUnits) (h : Minimal S.IsSeedPt 𝔰) {g : Fin N → S.LevelClassGroup} (hg : of O (∏ i, S.glob i (g i)) - 1 ∈ 𝔰) (i) :
    IsOfFinOrder (g i) := ArtinAllFieldsProofs.RatioQuotientCollision.general_faithful hS h hg i
theorem general_spares (hS : S.HasSplitArtinAndInjectiveUnits) (h : Minimal S.IsSeedPt 𝔰) {w : Place p} (hw : ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g))
    {𝔭} (h𝔭 : 𝔭 ∈ quots S 𝔰) : ¬ S.Collides 𝔭 w :=
  ArtinAllFieldsProofs.UnitKernelRegularity.general_spares' (fun _ hg => general_faithful hS h hg) hw h𝔭

theorem general_regular (hS : S.Large) (h : Minimal S.IsSeedPt 𝔰) : S.IsRegularPt 𝔰 :=
  ArtinAllFieldsProofs.UnitKernelRegularity.general_regular' hS h.prop.eis_le (fun _ hg => general_faithful (ArtinAllFieldsProofs.UnitKernelRegularity.hypU_of_large hS) h hg)
theorem general_regular_above (hS : S.Large) (h : Minimal S.IsSeedPt 𝔰) {ψ} {ψ' : F'.G → ℤ_[p]} (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0)
    (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) : (S.above l.le).IsRegularPt (baseChangeSeed l.le 𝔰) :=
  ArtinAllFieldsProofs.UnitKernelRegularity.general_regular_above' hS h.prop.eis_le (fun _ hg => general_faithful (ArtinAllFieldsProofs.UnitKernelRegularity.hypU_of_large hS) h hg) hψ h0 l hS'

theorem ratios_upSeed (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) :
    T.ratios (upSeed h 𝔰) = (fun i j => (S.ratios 𝔰 i j).comap (down h)) ∧ quots T (upSeed h 𝔰) = Ideal.comap (down h) '' quots S 𝔰 :=
  ArtinAllFieldsProofs.UnitKernelRegularity.ratios_upSeed' hT h
theorem ratios_baseChangeSeed (le : F' ≤ F) (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) (he : S.eis O N ≤ 𝔰) :
    (S.above le).eis O N ≤ baseChangeSeed le 𝔰 ∧ (S.above le).ratios (baseChangeSeed le 𝔰) = (fun i j => (S.ratios 𝔰 i j).comap (norm S le)) ∧
      quots _ (baseChangeSeed le 𝔰) = Ideal.comap (norm S le) '' quots S 𝔰 :=
  ArtinAllFieldsProofs.UnitKernelRegularity.ratios_quots_baseChangeSeed le hS hS' he
theorem upSeed_upSeed {V : F.Lev} (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (h' : T ≤ V) : upSeed h' (upSeed h 𝔰) = upSeed (h.trans h') 𝔰 :=
  ArtinAllFieldsProofs.UnitKernelRegularity.upSeed_upSeed' hT h h'
theorem baseChangeSeed_upSeed (le : F' ≤ F) (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (he : S.eis O N ≤ 𝔰) :
    baseChangeSeed le (upSeed h 𝔰) = upSeed (S := S.above le) (T := T.above le) h (baseChangeSeed le 𝔰) :=
  ArtinAllFieldsProofs.UnitKernelRegularity.baseChangeSeed_upSeed' le hS hS' h he

theorem isSeedPt_up (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (h𝔰 : S.IsSeedPt 𝔰) (hs : ∀ i j, i < j → Spares S T (S.ratios 𝔰 i j)) :
    T.IsSeedPt (upSeed h 𝔰) ∧ ∀ ψ ∈ S.homs (ZMod p), S.IsTransverse (S.ratios 𝔰) ψ → T.IsTransverse (T.ratios (upSeed h 𝔰)) ψ := by
  have := h𝔰.prime
  have e := (ratios_upSeed (𝔰 := 𝔰) hS hT h).1
  refine ⟨⟨inferInstance, Lev.eis_le_comap (c := Lev.lower h) (fun a => hS.artin_section _) h𝔰.eis_le, ?_⟩, fun ψ hψ ht i j lt hz hd => ?_⟩
  · rw [e]
    exact isSeed_up h𝔰.seed h hs
  · rw [e] at hz hd
    have z := (zeta_mem_down h (hs i j lt)).1 hz
    exact ht i j lt z ((dzeta_mem_down (ArtinAllFieldsProofs.CharacterArcRegularity.isLink_of_seed h𝔰.seed lt z).toIsZero h (hs i j lt) hψ).1 hd)
theorem isRegularPt_up (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) [𝔰.IsPrime] (he : S.eis O N ≤ 𝔰) (hr : S.IsRegularPt 𝔰)
    (hs : ∀ 𝔭 ∈ quots S 𝔰, Spares S T 𝔭) : T.IsRegularPt (upSeed h 𝔰) :=
  ArtinAllFieldsProofs.CharacterArcRegularity.regular_up hS hT h he hr hs

variable {ψ₀ : F.G → ZMod p}

theorem exists_level_isSeedPt_isTransverse (hS : S.Full) (h : F.IsStep F' ψ₀) (hψ : ψ₀ ∈ S.homs (ZMod p)) (h𝔰 : S.IsSeedPt 𝔰) :
    HoldsAtLargerLevel S fun T hT => T.Large ∧ T.IsSeedPt (upSeed hT 𝔰) ∧ ∀ 𝔱 ≤ upSeed hT 𝔰, Minimal T.IsSeedPt 𝔱 → T.IsTransverse (T.ratios 𝔱) ψ₀ := by
  have h𝒬 := ArtinAllFieldsProofs.CharacterArcRegularity.spares_finite (fun s : {s : Fin N × Fin N // s.1 < s.2} => S.ratios 𝔰 s.1.1 s.1.2)
    fun s => (ratios_free hS h𝔰 s.2.ne).1
  refine (ArtinAllFieldsProofs.CharacterArcRegularity.backports_forall h𝒬 (fun (s : {s : Fin N × Fin N // s.1 < s.2}) V hV => S.zeta ∈ S.ratios 𝔰 s.1.1 s.1.2 →
    ∀ 𝔮 ≤ (S.ratios 𝔰 s.1.1 s.1.2).comap (down hV), Minimal V.IsLink 𝔮 → V.zetaDifferential ψ₀ ∉ 𝔮) fun s => ?_).bind h𝒬 ?_
  · by_cases hz : S.zeta ∈ S.ratios 𝔰 s.1.1 s.1.2
    · exact (exists_level_dzeta_notMem hS (ArtinAllFieldsProofs.CharacterArcRegularity.isLink_of_seed h𝔰.seed s.2 hz) hψ (step_lift hS h hψ).2).mono h𝒬
        fun T hT _ k V hV n _ => k V hV fun w hw hw' => (n w hw hw').2 s
    · exact HoldsAtLargerLevel.of_self fun _ _ _ z => absurd z hz
  · intro T hT n k
    refine (exists_level_large T hS.witness hS.witnessBar).mono h𝒬 fun V hV m L => ?_
    have n' : ∀ w ∈ V, w ∉ S → w ∈ _ := fun w hw hw' => (em (w ∈ T)).elim (fun z => n w z hw') (m w hw)
    have hs : ∀ i j, i < j → Spares S V (S.ratios 𝔰 i j) := fun i j lt w hw hw' => (n' w hw hw').2 ⟨(i, j), lt⟩
    have u := hypU_of_full L.toFull
    obtain ⟨sp, -⟩ := isSeedPt_up (hypU_of_full hS) u (hT.trans hV) h𝔰 hs
    refine ⟨L, sp, fun 𝔱 le ht i j lt hz => ?_⟩
    have e := (ratios_upSeed (𝔰 := 𝔰) (hypU_of_full hS) u (hT.trans hV)).1
    have le' : V.ratios 𝔱 i j ≤ (S.ratios 𝔰 i j).comap (down (hT.trans hV)) := (Ideal.comap_mono le).trans (congrFun (congrFun e i) j).le
    have := (h𝔰.prime : 𝔰.IsPrime)
    exact k V hV n' ⟨(i, j), lt⟩ ((zeta_mem_down _ (hs i j lt)).1 (le' hz)) _ le' (general_link u ht lt hz)

theorem exists_level_isSeed_above (hS : S.Full) (h : F.IsStep F' ψ₀) (hψ : ψ₀ ∈ S.homs (ZMod p)) {ℓ : Fin N → Fin N → Ideal S.Λ}
    [∀ i j, (ℓ i j).IsPrime] (hp : ∀ i j, (p : S.Λ) ∈ ℓ i j) (hℓ : S.IsSeed ℓ) (ht : S.IsTransverse ℓ ψ₀) :
    HoldsAtLargerLevel S fun T hT => T.Large ∧ (T.above h.le).Large ∧ T.IsSeed (fun i j => (ℓ i j).comap (down hT)) ∧
      T.IsTransverse (fun i j => (ℓ i j).comap (down hT)) ψ₀ ∧
      (T.above h.le).IsSeed fun i j => ((ℓ i j).comap (down hT)).comap (norm T h.le) := by
  have h𝒬 := ArtinAllFieldsProofs.CharacterArcRegularity.spares_finite (fun s : {s : Fin N × Fin N // s.1 < s.2} => ℓ s.1.1 s.1.2)
    fun s => ArtinAllFieldsProofs.CharacterArcRegularity.isPlain_of_free hS inferInstance (hp _ _) fun z => (ArtinAllFieldsProofs.CharacterArcRegularity.isLink_of_seed hℓ s.2 z).free
  refine (ArtinAllFieldsProofs.CharacterArcRegularity.backports_forall h𝒬 (fun (s : {s : Fin N × Fin N // s.1 < s.2}) V hV => S.zeta ∈ ℓ s.1.1 s.1.2 →
    (V.above h.le).IsLink (((ℓ s.1.1 s.1.2).comap (down hV)).comap (norm V h.le))) fun s => ?_).bind h𝒬 ?_
  · by_cases hz : S.zeta ∈ ℓ s.1.1 s.1.2
    · refine (exists_level_isLink_above hS h hψ (ArtinAllFieldsProofs.CharacterArcRegularity.isLink_of_seed hℓ s.2 hz).toIsZero (ht _ _ s.2 hz)).mono h𝒬
        fun T hT _ k V hV n _ => ?_
      have sp : Spares (T.above h.le) (V.above h.le) (((ℓ s.1.1 s.1.2).comap (down hT)).comap (norm T h.le)) := fun w hw hw' c =>
        (n w hw fun z => hw' (hT z)).2 s ((collides_down hT).1 ((collides_norm (by simpa using hp _ _) h.le).1 c))
      have := isLink_up k (T := V.above h.le) hV sp
      rw [Ideal.comap_comap, norm_down, ← Ideal.comap_comap] at this
      rwa [← down_down hT hV, ← Ideal.comap_comap]
    · exact HoldsAtLargerLevel.of_self fun _ _ _ z => absurd z hz
  · intro T hT n k
    refine (exists_level_large_and_above_large h (S.homs_mono hT hψ)).mono h𝒬 fun V hV m L => ?_
    have n' : ∀ w ∈ V, w ∉ S → w ∈ _ := fun w hw hw' => (em (w ∈ T)).elim (fun z => n w z hw') (m w hw)
    have hs : ∀ i j, i < j → Spares S V (ℓ i j) := fun i j lt w hw hw' => (n' w hw hw').2 ⟨(i, j), lt⟩
    refine ⟨L.1, L.2, isSeed_up hℓ _ hs, fun i j lt hz hd => ?_, ?_⟩
    · have z := (zeta_mem_down _ (hs i j lt)).1 hz
      exact ht i j lt z ((dzeta_mem_down (ArtinAllFieldsProofs.CharacterArcRegularity.isLink_of_seed hℓ lt z).toIsZero _ (hs i j lt) hψ).1 hd)
    · exact ArtinAllFieldsProofs.CharacterArcRegularity.isSeed_above (fun i j _ => ⟨inferInstance, by simpa using hp i j⟩) (isSeed_up hℓ _ hs) h.le h.galois
        (ArtinAllFieldsProofs.CharacterArcRegularity.unramOutside_of_ker h.le (S.homs_mono (hT.trans hV) hψ) fun g hg => (h.ker g).2 hg)
        fun i j lt hz => k V hV n' ⟨(i, j), lt⟩ ((zeta_mem_down _ (hs i j lt)).1 hz)

theorem exists_towerSeed (hS : S.Full) (h : F.IsStep F' ψ₀) (hψ : ψ₀ ∈ S.homs (ZMod p))
    (hsh : ∀ w ∈ S, Van ψ₀ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G) (h𝔰 : S.IsSeedPt 𝔰) (ht : S.IsTransverse (S.ratios 𝔰) ψ₀) :
    ∃ (T : F.Lev) (le : S.DeepLE T) (ψ ξ : _), bar ψ = ψ₀ ∧ IsTowerSeed T ψ ξ (upSeed le.le 𝔰) := by
  let I : {s : Fin N × Fin N // s.1 < s.2} → Ideal S.Λ := fun s => S.ratios 𝔰 s.1.1 s.1.2
  obtain ⟨T, le, ψ, ξ, hs, hb, ht', hl⟩ := exists_towers hS h hψ hsh (𝓝 := Set.range I) (𝓛 := {𝔭 ∈ Set.range I | S.zeta ∈ 𝔭})
    (Set.finite_range I) (by rintro _ ⟨s, rfl⟩; exact (ratios_free hS h𝔰 s.2.ne).1) (Set.sep_subset _ _)
    (by rintro _ ⟨⟨s, rfl⟩, hz⟩; exact ⟨ArtinAllFieldsProofs.CharacterArcRegularity.isLink_of_seed h𝔰.seed s.2 hz, ht _ _ s.2 hz⟩)
  have u := hypU_of_full (full_mono hS le)
  have sp : ∀ i j, i < j → Spares S T (S.ratios 𝔰 i j) := fun i j lt => hs _ ⟨⟨(i, j), lt⟩, rfl⟩
  refine ⟨T, le, ψ, ξ, hb, ht', (isSeedPt_up (hypU_of_full hS) u le.le h𝔰 sp).1, fun i j lt hz => ?_⟩
  have := h𝔰.prime
  rw [(ratios_upSeed (𝔰 := 𝔰) (hypU_of_full hS) u le.le).1] at hz ⊢
  exact hl _ ⟨⟨⟨(i, j), lt⟩, rfl⟩, (zeta_mem_down _ (sp i j lt)).1 hz⟩

variable {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]}

theorem IsTowerSeed.above (h : IsTowerSeed S ψ ξ 𝔰) (l : IsLayer ψ n ψ') : (S.above l.le).IsSeedPt (baseChangeSeed l.le 𝔰) := by
  have := h.seed.prime
  have hU : S.HasSplitArtinAndInjectiveUnits := hypU_of_full (h.towers.isTowerLayer_above (isLayer_zero ψ)).large.toFull
  obtain ⟨he, er, -⟩ := ratios_baseChangeSeed (𝔰 := 𝔰) l.le hU (hypU_of_full (h.towers.isTowerLayer_above l).large.toFull) h.seed.eis_le
  refine ⟨inferInstance, he, ?_⟩
  rw [er]
  obtain ⟨φ₀, hL⟩ := h.towers.lines
  obtain ⟨g, -, hg⟩ := hL.moves
  obtain ⟨-, -, hG, hu, -⟩ := l.spec h.towers.hom fun e => hg (congrFun e g)
  exact ArtinAllFieldsProofs.CharacterArcRegularity.isSeed_above (fun i j _ => ⟨inferInstance, by simpa using h.seed.eis_le Lev.p_mem_eis⟩) h.seed.seed l.le hG hu
    fun i j lt hz => (IsTowerLink.isTowerLayerLink_above h.towers (h.link i j lt hz) l).toIsLink

theorem IsTowerSeed.towerFor {κ : Type} [Field κ] {x : Pt O (S.Tor N) κ} (h : IsTowerSeed S ψ ξ x.centre) : IsTowerFor ψ x := by
  refine ⟨h.towers.hom, fun w hw => ?_, fun F' n ψ' l => ?_, fun n => ?_⟩
  · by_cases hv : Van ψ w
    · exact .inl hv
    · obtain ⟨g, hg, e, -⟩ := h.towers.onto w hw hv 1 0
      exact .inr ⟨fun hb => one_ne_zero (α := ZMod p) (by simpa [bar, e] using hb g hg), (h.towers.shallow w hw).resolve_left hv⟩
  · obtain ⟨ht, hq, -⟩ := h.towers.toIsTwin.layer l
    exact ⟨fun w hw => (ht.witness w hw).imp fun g hg => ⟨hg.1, hg.2.1⟩, hq, (h.towers.isTowerLayer_above l).large, h.above l⟩
  · exact ArtinAllFieldsProofs.CharacterArcRegularity.exists_isAdapted_baseChange_choose x h.towers h.seed h.link
      (fun F' le hT => (ratios_baseChangeSeed (𝔰 := x.centre) le (hypU_of_full (h.towers.isTowerLayer_above (isLayer_zero ψ)).large.toFull) hT h.seed.eis_le).2.1) n

end ArtinAllFields.BaseChange₃
