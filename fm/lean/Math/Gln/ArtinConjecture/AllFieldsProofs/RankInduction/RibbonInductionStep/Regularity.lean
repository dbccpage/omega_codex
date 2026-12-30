import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.BlockFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonErrorCalculus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)} {m : ℕ}

theorem codim_minimal {R : Type} [CommRing R] {J 𝔮 : Ideal R} (h : 𝔮 ∈ J.minimalPrimes) : codim J 𝔮 = 0 := by
  have : 𝔮.IsPrime := h.1.1
  have : (𝔮.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact h.1.2)
  have key := Ideal.minimalPrimes_map_of_surjective (Ideal.Quotient.mk_surjective (I := J)) ⊥
  rw [Ideal.map_bot, bot_sup_eq, Ideal.mk_ker] at key
  unfold codim
  rw [Ideal.height_eq_zero_iff]
  show _ ∈ (⊥ : Ideal (R ⧸ J)).minimalPrimes
  rw [key]
  exact ⟨𝔮, h, rfl⟩

theorem defAt_of_flat (H : LadderSegmentFamilies 𝔜 I) (U : Uniserial 𝔩) (hV : IsLocal V 𝔩)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
    {α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D} (hβ : ∀ v g, β v g ∉ ordinaryBlockComponent O D)
    (hE : Always A fun a n b S => ∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g
      (blockMap O D n b (α v g)) (blockMap O D n b (β v g)))
    {a : ℕ} (ha : D.N ∣ a)
    (hout : ∃ᶠ S in high A, ∃ 𝔭, Nice ((blk D 0).locus (𝔜.pt a (2 * D.b)) S) 𝔭 (𝔜.pt a _) ∧ Whole 0 𝔭 ∧
      𝔭.comap (blockMap O D _ 0) = 𝔩 ∧ InCodimOne ((blk D 0).locus (𝔜.pt a _) S) 𝔭 (Flat (I a _ 0 S)))
    (v : DistinguishedWildPrimes D) (g : Dec v.1.1) :
    DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩 := by
  classical
  have hq0 : (ordinaryBlockComponent O D).IsPrime := (uniserial_ordinaryBlockComponent (O := O) (D := D)).prime
  obtain ⟨hJ, -⟩ := U.regAt
  refine hJ.hartogs hq0 ⟨α v g, β v g, hβ v g, fun x y => ?_⟩ ?_
  · constructor <;> intro h <;> convert (ordinaryBlockComponent O D).neg_mem h using 1 <;> ring
  intro 𝔮 hq hle hle' hcod
  by_cases hβq : β v g ∈ 𝔮
  swap
  · exact ⟨α v g, β v g, hβq, by show β v g * α v g - α v g * β v g ∈ ordinaryBlockComponent O D; rw [mul_comm, sub_self]; exact zero_mem _⟩
  have hs : IsSeg D a (2 * D.b) 0 := ⟨ha, dvd_refl _, dvd_zero _, by omega⟩
  obtain ⟨S, ⟨𝔭, hN, hW, hc, hF⟩, ⟨hU, hES⟩, hmS, hfam⟩ :=
    (hout.and_eventually ((((𝔜.base a (2 * D.b)).eventually_isUnobstructed.filter_mono high_le).and (hE hs)).and ((hm hs).and (H.family hs)))).exists
  have hstd : (blk D 0).Std (2 * D.b) 0 := ⟨fun _ _ _ => rfl, fun v hv => by simp [RankInduction₂.blk] at hv⟩
  have hnice := hU.nice (hU.at_of_std hstd)
  have hG := hV.ribbon hU hs.le
  have hblk : blks O D ≤ ordinaryBlockComponent O D := hV.one ▸ hV.ge 1
  have hp𝔭 : (p : 𝒰 O D.K (2 * D.b)) ∉ 𝔭 := fun h => U.char (by
    rw [← hc, Ideal.mem_comap, map_natCast]; exact h)
  obtain ⟨-, hsat𝔭⟩ := hV.flat_galois hU hs.le hN hp𝔭 hW hc.le
  have hYsat : (blk D 0).locus (𝔜.pt a (2 * D.b)) S =
      sat (blockTriangularIdeal O D (2 * D.b) 0 S ⊔ (ordinaryBlockComponent O D).map (blockMap O D (2 * D.b) 0)) 𝔭 := by
    rw [← hG.one, hsat𝔭 1, hV.one]
  have hbtY : blockTriangularIdeal O D (2 * D.b) 0 S ≤ (blk D 0).locus (𝔜.pt a (2 * D.b)) S := (blockTriangularIdeal_le_all (blk D 0)).trans hnice.ge
  have hcomap := hU.comap_blockMap hs.le hstd (by simp [RankInduction₂.blk]) (fun v _ j hj => by simp [RankInduction₂.blk] at hj)
  have hoY : (ordinaryBlockComponent O D).map (blockMap O D (2 * D.b) 0) ≤ (blk D 0).locus (𝔜.pt a (2 * D.b)) S :=
    Ideal.map_le_iff_le_comap.2 hcomap.ge
  have hNall : Nice ((blk D 0).all O (2 * D.b) S) 𝔭 (𝔜.pt a (2 * D.b)) := ⟨hN.prime, hnice.ge.trans hN.ge, hN.le, hN.avoids⟩
  have hZ : tIdeal O D (2 * D.b) ∅ = ⊥ := by simp [tIdeal]
  have hsm := hU.smooth_block hs.le hNall hp𝔭 hW (Z := ∅) (by rw [hZ]; exact bot_le)
  have hI0Y : blockTriangularIdeal O D (2 * D.b) 0 S ⊔ (blks O D).map (blockMap O D (2 * D.b) 0) ⊔ tIdeal O D (2 * D.b) ∅ ≤
      (blk D 0).locus (𝔜.pt a (2 * D.b)) S := by
    rw [hZ, sup_bot_eq]; exact sup_le hbtY ((Ideal.map_mono hblk).trans hoY)
  obtain ⟨𝔮'', hq'', hI0q, hq𝔭, hcq⟩ := hsm.goingDown hq (hblk.trans hle) (by rw [hc]; exact hle')
  have hYq'' : (blk D 0).locus (𝔜.pt a (2 * D.b)) S ≤ 𝔮'' := by
    rw [hYsat]
    exact sat_le hq'' (sup_le (le_sup_left.trans (le_sup_left.trans hI0q)) (Ideal.map_le_iff_le_comap.2 (hcq ▸ hle))) hq𝔭
  obtain ⟨𝔮', hmin, hq'q''⟩ := Ideal.exists_minimalPrimes_le
    (sup_le hYq'' (Ideal.map_le_iff_le_comap.2 hcq.ge) : (blk D 0).locus (𝔜.pt a (2 * D.b)) S ⊔ 𝔮.map (blockMap O D (2 * D.b) 0) ≤ 𝔮'')
  have hq' : 𝔮'.IsPrime := hmin.1.1
  have hY' : (blk D 0).locus (𝔜.pt a (2 * D.b)) S ≤ 𝔮' := le_sup_left.trans hmin.1.2
  have hcq' : 𝔮'.comap (blockMap O D (2 * D.b) 0) = 𝔮 :=
    le_antisymm (hcq ▸ Ideal.comap_mono hq'q'') (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans hmin.1.2))
  have h𝔮'𝔭 : 𝔮' ≤ 𝔭 := hq'q''.trans hq𝔭
  have : IsNoetherianRing (𝒰 O D.K (2 * D.b) ⧸ (blk D 0).locus (𝔜.pt a (2 * D.b)) S) := by
    have := hU.isCompleteNoetherianLocal_locus (hU.at_of_std hstd); infer_instance
  have hsm3 := (hsm.sup (𝔠' := ordinaryBlockComponent O D) (by rw [hc]; exact U.ge)).congr (I' := (blk D 0).locus (𝔜.pt a (2 * D.b)) S)
    ((sup_le hI0Y hoY).trans (le_sat hN.prime))
    (by rw [hYsat]; exact sat_mono (sup_le_sup_right (le_sup_left.trans le_sup_left) _) le_rfl)
    (sup_le (hblk.trans hcomap.ge) hcomap.ge)
  have hcd := (hsm3.mono hq' hY' h𝔮'𝔭).codim_eq
  rw [hcq', sup_eq_right.2 hblk, codim_minimal hmin, add_zero] at hcd
  have hcod' := hcd.le.trans hcod
  have hF' := hF 𝔮' hq' hY' h𝔮'𝔭 hcod'
  have hN' : Nice ((blk D 0).locus (𝔜.pt a (2 * D.b)) S) 𝔮' (𝔜.pt a (2 * D.b)) :=
    ⟨hq', hY', h𝔮'𝔭.trans hN.le, fun v i k hik => (hN.avoids v hik).imp fun g hg h => hg (h𝔮'𝔭 h)⟩
  have hp' : (p : 𝒰 O D.K (2 * D.b)) ∉ 𝔮' := fun h => hp𝔭 (h𝔮'𝔭 h)
  have hW' : Whole 0 𝔮' := fun j h1 h2 h => hW j h1 h2 (h𝔮'𝔭 h)
  obtain ⟨hflG, hsat'⟩ := hV.flat_galois hU hs.le hN' hp' hW' (hcq'.le.trans hle')
  have hw : data O D.K (2 * D.b) (uT O D.K (2 * D.b)).w = (uS O D.K (2 * D.b)).w := by
    have := congrArg (fun P : Dat D.K (2 * D.b) (𝒰 O D.K (2 * D.b)) => P.w) (map_data (p := p) (O := O) (F := D.K) (n := 2 * D.b)); simpa [Sol.dat] using this
  have hfB : (uB O D).f v g ∈ ordinaryBlockComponent O D :=
    ArtinAllFieldsProofs.RibbonErrorCalculus.blockFunction_mem_ordinary_of_le_maximalIdeal (hblk.trans (U.ge.trans (le_maximalIdeal U.prime.ne_top))) v g
  have hr : (uT O D.K (2 * D.b)).f S v g ∈ hecke ((blk D 0).locus (𝔜.pt a (2 * D.b)) S) := by
    have h1 := hbtY (data_f (S := S) hs.le v g)
    have h2 := hoY (Ideal.mem_map_of_mem (blockMap O D (2 * D.b) 0) hfB)
    simpa using add_mem h1 h2
  have hG' : IsRibbon ((data O D.K (2 * D.b)).toRingHom (uT O D.K (2 * D.b)).w) (galois V (𝔜.pt a (2 * D.b)) 0 S)
      ((blk D 0).locus (𝔜.pt a (2 * D.b)) S) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw]; exact hG
  have hflG' : FlatAt ((data O D.K (2 * D.b)).toRingHom (uT O D.K (2 * D.b)).w) (galois V (𝔜.pt a (2 * D.b)) 0 S) 𝔮' := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw]; exact hflG
  obtain ⟨a1, b1, hb1, he1⟩ := hfam.toIsRibbon.defAt_err hG' rfl hmS hr hq' hY' hF' hflG'
  obtain ⟨a0, b0, hb0, hiff⟩ := hfam.toIsRibbon.isRat_err hG' rfl hmS hr
  have e1 := (hiff _ _).1 he1
  have e2 := (hiff _ _).1 (hES v g)
  have hk : a1 * blockMap O D (2 * D.b) 0 (β v g) - blockMap O D (2 * D.b) 0 (α v g) * b1 ∈
      (blk D 0).locus (𝔜.pt a (2 * D.b)) S := by
    refine (hG.prime.mem_or_mem ?_).resolve_left hb0
    have := sub_mem (Ideal.mul_mem_left _ (blockMap O D (2 * D.b) 0 (β v g)) e1) (Ideal.mul_mem_left _ b1 e2)
    convert this using 1; ring
  have hYsat' : (blk D 0).locus (𝔜.pt a (2 * D.b)) S =
      sat (blockTriangularIdeal O D (2 * D.b) 0 S ⊔ (ordinaryBlockComponent O D).map (blockMap O D (2 * D.b) 0)) 𝔮' := by
    rw [← hG.one, hsat' 1, hV.one]
  rw [hYsat'] at hk
  obtain ⟨u, hu, hu'⟩ := (mem_sat hq').1 hk
  have hβ𝔠 : ordinaryBlockComponent O D ⊔ Ideal.span {β v g} ≤ 𝔮 := sup_le hle ((Ideal.span_singleton_le_iff_mem _).2 hβq)
  have hsm5 := (hsm.mono hq' (hI0Y.trans hY') h𝔮'𝔭).sup (𝔠' := ordinaryBlockComponent O D ⊔ Ideal.span {β v g}) (by rw [hcq']; exact hβ𝔠)
  have hmemα : blockMap O D (2 * D.b) 0 (α v g) * (u * b1) ∈
      blockTriangularIdeal O D (2 * D.b) 0 S ⊔ (blks O D).map (blockMap O D (2 * D.b) 0) ⊔ tIdeal O D (2 * D.b) ∅ ⊔
        (ordinaryBlockComponent O D ⊔ Ideal.span {β v g}).map (blockMap O D (2 * D.b) 0) := by
    have hsub : blockTriangularIdeal O D (2 * D.b) 0 S ⊔ (ordinaryBlockComponent O D).map (blockMap O D (2 * D.b) 0) ≤
        blockTriangularIdeal O D (2 * D.b) 0 S ⊔ (blks O D).map (blockMap O D (2 * D.b) 0) ⊔ tIdeal O D (2 * D.b) ∅ ⊔
          (ordinaryBlockComponent O D ⊔ Ideal.span {β v g}).map (blockMap O D (2 * D.b) 0) :=
      sup_le_sup (le_sup_left.trans le_sup_left) (Ideal.map_mono le_sup_left)
    have h1 := hsub hu'
    have h2 : blockMap O D (2 * D.b) 0 (β v g) ∈ (ordinaryBlockComponent O D ⊔ Ideal.span {β v g}).map (blockMap O D (2 * D.b) 0) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have := sub_mem (Ideal.mul_mem_left _ (u * a1) (Ideal.mem_sup_right h2)) h1
    convert this using 1; ring
  have hsat5 := hsm5.colon_le (α v g) hmemα
  by_contra hno
  have hcol : (blks O D ⊔ (ordinaryBlockComponent O D ⊔ Ideal.span {β v g})).colon {α v g} ≤ 𝔮 := by
    intro d hd
    by_contra hd𝔮
    apply hno
    have hd' : d * α v g ∈ ordinaryBlockComponent O D ⊔ Ideal.span {β v g} := by
      have := (Submodule.mem_colon.1 hd) (α v g) rfl
      rwa [smul_eq_mul, ← sup_assoc, sup_eq_right.2 hblk] at this
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hd'
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    exact ⟨e, d, hd𝔮, by show d * α v g - e * β v g ∈ ordinaryBlockComponent O D; rw [← hyz]; simpa using hy⟩
  have hle5 : sat (blockTriangularIdeal O D (2 * D.b) 0 S ⊔ (blks O D).map (blockMap O D (2 * D.b) 0) ⊔ tIdeal O D (2 * D.b) ∅ ⊔
      (ordinaryBlockComponent O D ⊔ Ideal.span {β v g}).map (blockMap O D (2 * D.b) 0) ⊔
      ((blks O D ⊔ (ordinaryBlockComponent O D ⊔ Ideal.span {β v g})).colon {α v g}).map (blockMap O D (2 * D.b) 0)) 𝔮' ≤ 𝔮' :=
    sat_le hq' (sup_le (sup_le (hI0Y.trans hY') (Ideal.map_le_iff_le_comap.2 (hcq' ▸ hβ𝔠)))
      (Ideal.map_le_iff_le_comap.2 (hcq' ▸ hcol))) le_rfl
  exact (hq'.mem_or_mem (hle5 hsat5)).elim hu hb1


end ArtinAllFieldsProofs.RibbonErrorCalculus
