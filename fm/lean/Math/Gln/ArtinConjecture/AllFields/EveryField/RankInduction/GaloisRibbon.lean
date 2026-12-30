import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwoFlags
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonGerm.Germ
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.AdjoinEquations
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.TurnedFlag
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.FrameChange
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.SmoothBlock
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.Main
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {k b : ℕ} {𝔩 : Ideal (𝔹 O D)} {V : ℕ → Ideal (𝔹 O D)} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}

theorem IsUnobstructed₃.smooth_block (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (N : Nice ((blk D b).all O n S) 𝔭 𝔶) (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (w : Whole b 𝔭)
    {Z} (hZ : tIdeal O D n Z ≤ 𝔭) :
    SmoothAt (blockMap O D n b) (blks O D) (blockTriangularIdeal O D n b S ⊔ (blks O D).map (blockMap O D n b) ⊔ tIdeal O D n Z) 𝔭 :=
  ArtinAllFieldsProofs.BlockCountTangentBound.smooth_block_of_A (ArtinAllFieldsProofs.BlockDiagonalPoints.blockDiagonalSmoothOverBlocks_of_le h) U h N h0 w hZ

namespace IsLocal
variable (hV : IsLocal V 𝔩)
include hV
theorem ribbon (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) : IsRibbon (uS O _ n).w (galois V 𝔶 b S) ((blk D b).locus 𝔶 S) := by
  have N := ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_nice (b := b) U
  have h0 := ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.natCast_notMem_block_locus (b := b) U
  have w := ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_whole (b := b) U
  have s := U.smooth_block h (U.nice_all (U.at_of_std ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_std) N) h0 w (Z := ∅) (by simp [tIdeal])
  exact (ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.germ hV U h N w s (by rw [ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_comap U h]; exact hV.flat)).1
theorem flat_galois (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (N : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶) (h0 : (p : 𝒰 O D.K n) ∉ 𝔭) (w : Whole b 𝔭)
    (l : 𝔭.comap (blockMap O D n b) ≤ 𝔩) :
    FlatAt (uS O _ n).w (galois V 𝔶 b S) 𝔭 ∧ ∀ m, galois V 𝔶 b S m = sat (blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b)) 𝔭 :=
  (ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.germ hV U h N w (U.smooth_block h (U.nice_all (U.at_of_std ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_std) N) h0 w (Z := ∅) (by simp [tIdeal]))
    (hV.flatAt.mono l)).2
theorem galois_anti (U : IsUnobstructed₃ 𝔶 S) (U' : IsUnobstructed₃ 𝔶 T) (l : S ≤ T) (h : b + 2 * D.b ≤ n) (m) : galois V 𝔶 b T m ≤ galois V 𝔶 b S m := by
  have a := U.at_of_std (ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_std (b := b))
  have N := U.nice a
  have hV' : IsLocal V (ordinaryBlockComponent O D) := ⟨hV.toIsRibbon, hV.ge, hV.flat⟩
  have e := (hV'.flat_galois U' h ⟨N.prime, locus_mono le_rfl l U U' a.toValid a, N.le, N.avoids⟩
    (ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.natCast_notMem_block_locus U) (ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_whole U) (ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_comap U h).le).2 m
  rw [e, galois]
  exact sat_mono (sup_le_sup_right (sup_le_sup_right (sols_anti l) _) _) le_rfl
theorem ribbon_edgeDivisor (U : IsUnobstructed₃ 𝔶 S) (C : Cut n) (h : b + 2 * D.b ≤ C.k) :
    ∃ G, IsRibbon (uS O _ n).w G ((edgeDivisor D (C.c + b) C.edge).locus 𝔶 S) ∧ ∀ m, galois V 𝔶 (C.c + b) S m ⊔ tIdeal O D n {C.edge} ≤ G m ∧
      blockTriangularIdeal O D C.k b S ⊔ (V m).map (blockMap O D _ b) ≤ (G m).comap (C.constituentSubMap O _) ∧ Cond.all O C.k' {} S ≤ (G m).comap (C.other O _) := by
  have cn : C.c + C.k ≤ n := Summands₂.cut_le C
  have hc : C.c + b + 2 * D.b ≤ n := by omega
  have sd : (edgeDivisor D (C.c + b) C.edge).Std n (C.c + b) := ⟨fun _ _ _ => rfl, fun _ a => a.elim⟩
  have sb : (blk D (C.c + b)).Std n (C.c + b) := ⟨fun _ _ _ => rfl, fun _ a => a.elim⟩
  have hd := U.at_of_std sd
  have hb := U.at_of_std sb
  set Y' := (edgeDivisor D (C.c + b) C.edge).locus 𝔶 S
  have N₀ := U.nice hd
  have pr := N₀.prime
  have N : Nice ((blk D (C.c + b)).locus 𝔶 S) Y' 𝔶 :=
    { N₀ with ge := locus_mono (ArtinAllFieldsProofs.SmoothAdjoinEquations.blk_ideal_le (b := C.c + b) (𝔠 := edgeDivisor D (C.c + b) C.edge) rfl (uS O D.K n).toLoc) le_rfl U U hb.toValid hd }
  have h0 : (p : 𝒰 O D.K n) ∉ Y' := fun a => (U.p_mem hd).1 a
  have wh : Whole (C.c + b) Y' := fun j a a' m => by
    have e : j.1 = C.edge := (U.t_mem hd j).1 m
    obtain ⟨_, _, _ | _, _⟩ := C <;> simp only [Cut.c, Cut.edge, cond] at * <;> omega
  have cb : Y'.comap (blockMap O D n (C.c + b)) = ordinaryBlockComponent O D := U.comap_blockMap hc sd not_false fun _ _ _ a => a.elim
  have hV' : IsLocal V (ordinaryBlockComponent O D) := { hV with flatAt := hV.flat }
  have fg := (hV'.flat_galois U hc N h0 wh cb.le).2
  have hZ : tIdeal O D n {C.edge} ≤ Y' := Ideal.span_le.2 fun _ ⟨j, a, e⟩ => e ▸ (U.t_mem hd j).2 a
  have sm := U.smooth_block hc (U.nice_all hb N) h0 wh hZ
  set f := blockMap O D n (C.c + b)
  set I₀ := blockTriangularIdeal O D n (C.c + b) S ⊔ (blks O D).map f ⊔ tIdeal O D n {C.edge}
  have tri : blockTriangularIdeal O D n (C.c + b) S ≤ I₀ := le_sup_left.trans le_sup_left
  have eq : sat (I₀ ⊔ (ordinaryBlockComponent O D).map f) Y' = Y' := by
    refine le_antisymm (sat_le pr (sup_le sm.mem (Ideal.map_le_iff_le_comap.2 cb.ge)) le_rfl) ?_
    have l₁ : (blk D (C.c + b)).all O n S ≤ sat (I₀ ⊔ (ordinaryBlockComponent O D).map f) Y' := by
      refine ((U.nice hb).ge.trans (((hV'.ribbon U hc).one).ge.trans (fg 1).le)).trans ?_
      rw [hV.one]
      exact sat_mono (sup_le_sup_right tri _) le_rfl
    refine (U.sat_eq hd { N₀ with ge := le_rfl }).ge.trans ((sat_mono ?_ le_rfl).trans (ArtinAllFieldsProofs.SmoothAdjoinEquations.sat_sat pr))
    refine sup_le (le_sup_left.trans l₁) (Ideal.span_le.2 fun r e => ?_)
    have m {r} (e : (blk D (C.c + b)).Eqn O (uS O D.K n).toLoc r) : r ∈ sat (I₀ ⊔ (ordinaryBlockComponent O D).map f) Y' :=
      l₁ (Ideal.mem_sup_right e.mem)
    cases e with
    | w => exact m .w
    | tri v g i l a => exact m (.tri v g i l a)
    | chr v g i => exact m (.chr v g i)
    | tors v g j a => exact m (.tors v g j a)
    | wt v g i x a c => exact m (.wt v g i x a c)
    | zero j a => exact le_sat pr (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨j, a, rfl⟩)))
    | cut v g i l a => exact absurd a (by simp [edgeDivisor, blk, Across])
    | half v g i l a _ => exact a.elim
    | tie v g i l a => exact a.elim
    | modp x a _ => exact a.elim
  have R := (sm.ribbon hV.toIsRibbon hV.ge (cb.symm ▸ hV.flat) (eq.symm ▸ pr)).1
  rw [eq, show f (uB O D).w = (uS O D.K n).w from congrArg (fun P : Blk D _ => P.w) (map_blockMap hc)] at R
  refine ⟨_, R, fun m => ?_⟩
  have gI : I₀ ≤ sat (I₀ ⊔ (V m).map f) Y' := le_sup_left.trans (le_sat pr)
  have gT : tIdeal O D n {C.edge} ≤ sat (I₀ ⊔ (V m).map f) Y' := le_sup_right.trans gI
  have gS : sols O n S ≤ sat (I₀ ⊔ (V m).map f) Y' := le_sup_left.trans (tri.trans gI)
  have gB : Ideal.span {r | BlockTri D (C.c + b) (uS O D.K n).toLoc r} ≤ sat (I₀ ⊔ (V m).map f) Y' :=
    le_sup_right.trans (tri.trans gI)
  refine ⟨sup_le ((fg m).le.trans (sat_mono (sup_le_sup_right tri _) le_rfl)) gT, sup_le (sup_le ?_ ?_) ?_,
    ArtinAllFieldsProofs.SmoothAdjoinEquations.other_all_le C ⟨by omega, by omega⟩ gS gT gB⟩
  · refine (sols_le_summand cn).trans (Ideal.comap_mono (sup_le gS ((Ideal.span_mono ?_).trans gT)))
    rintro _ ⟨j, a, rfl⟩
    refine ⟨j, ?_, rfl⟩
    obtain ⟨_, _, _ | _, _⟩ := C <;> simp only [ends, Cut.c, Cut.edge, cond, Set.mem_setOf_eq, Set.mem_singleton_iff] at a ⊢ <;> omega
  · refine Ideal.span_le.2 fun r e => gB ?_
    have e' : BlockTri D b ((uS O D.K C.k).map (C.constituentSubMap O D.K)).toLoc (C.constituentSubMap O D.K r) :=
      ArtinAllFieldsProofs.SmoothAdjoinEquations.blockTri_map (C.constituentSubMap O D.K).toRingHom e
    rw [map_subMap cn] at e'
    exact ArtinAllFieldsProofs.SmoothAdjoinEquations.tri_sub cn (fun v i _ a => ArtinAllFieldsProofs.SmoothAdjoinEquations.wt_none.2 fun x =>
      ArtinAllFieldsProofs.SmoothAdjoinEquations.wt_none.1 a ⟨x.1, by omega, by omega⟩) e'
  · refine Ideal.map_le_iff_le_comap.2 fun x a => le_sat pr (Ideal.mem_sup_right ?_)
    change C.constituentSubMap O D.K (blockMap O D C.k b x) ∈ _
    rw [← AlgHom.comp_apply, ArtinAllFieldsProofs.SmoothAdjoinEquations.subMap_comp_blockMap cn h]
    exact Ideal.mem_map_of_mem _ a
theorem ribbon_twoFlags {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k) (e) :
    ∃ G, IsRibbon (uS O _ _).w G (twoFlags 𝔶 S b e) ∧ ∀ m, galois V 𝔶 b S m ⊔ (galois V 𝔶 (k + 1 + b) S m).map (turn O D _ e) ≤ G m := by
  have hn : b + 2 * D.b ≤ k + k + 1 := by omega
  have hn' : k + 1 + b + 2 * D.b ≤ k + k + 1 := by omega
  have e2 : (k + k + 1) / 2 = k := by omega
  have hb := U.at_of_std (𝔠 := blk D b) (b := b) ⟨fun _ _ _ => rfl, fun _ a => a.elim⟩
  have hb' := U.at_of_std (𝔠 := blk D (k + 1 + b)) (b := k + 1 + b) ⟨fun _ _ _ => rfl, fun _ a => a.elim⟩
  have st : (tied D b).Std (k + k + 1) b :=
    ⟨fun _ _ _ => rfl, fun _ a => ⟨a, ⟨k, by omega⟩, not_false, .inl (by omega)⟩⟩
  have st' : (tied D (k + 1 + b)).Std (k + k + 1) (k + 1 + b) :=
    ⟨fun _ _ _ => rfl, fun _ a => ⟨a, ⟨k, by omega⟩, not_false, .inr (by omega)⟩⟩
  have hd := U.at_of_std st
  set Yt := (tied D b).locus 𝔶 S
  have Nt := U.nice hd
  have ek : (k + k + 1) / 2 + 1 + b = k + 1 + b := by omega
  have et : (tied D (k + 1 + b)).locus 𝔶 S = Yt := by
    have := (tied_eq (O := O) (D := D) (n := k + k + 1) (𝔶 := 𝔶) (S := S) (j := 0) ⟨k, by omega⟩ (b := b) (by omega)).1
    rwa [ek] at this
  have rg := U.regAt_twoFlags h e
  have hJ : twoFlags 𝔶 S b e = sat ((blk D b).locus 𝔶 S ⊔ ((blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e)) Yt := by
    rw [twoFlags, ek]
  rw [hJ]
  set T := turn O D (k + k + 1) e
  set f := blockMap O D (k + k + 1) b
  set f' := blockMap O D (k + k + 1) (k + 1 + b)
  set P := uS O D.K (k + k + 1)
  set J := sat ((blk D b).locus 𝔶 S ⊔ ((blk D (k + 1 + b)).locus 𝔶 S).map T) Yt
  have q : J.IsPrime := rg.isPrime_sat
  have lJ : J ≤ Yt := sat_le Nt.prime rg.le le_rfl
  have y1 : (blk D b).locus 𝔶 S ≤ J := le_sup_left.trans (le_sat Nt.prime)
  have y2 : (blk D (k + 1 + b)).locus 𝔶 S ≤ J.comap T := Ideal.map_le_iff_le_comap.1 (le_sup_right.trans (le_sat Nt.prime))
  have N : Nice ((blk D b).locus 𝔶 S) J 𝔶 :=
    ⟨q, y1, lJ.trans Nt.le, fun v _ _ ne => (Nt.avoids v ne).imp fun g a m => a (lJ m)⟩
  have cT : Yt.comap T = Yt := U.comap_turn_tied h e
  have lJ' : J.comap T ≤ Yt := (Ideal.comap_mono lJ).trans cT.le
  have N' : Nice ((blk D (k + 1 + b)).locus 𝔶 S) (J.comap T) 𝔶 :=
    ⟨q.comap _, y2, lJ'.trans Nt.le, fun v _ _ ne => (Nt.avoids v ne).imp fun g a m => a (lJ' m)⟩
  have h0 : (p : 𝒰 O D.K (k + k + 1)) ∉ J := fun a => (U.p_mem hd).1 (lJ a)
  have ht (j) : P.t j ∉ J := fun a => ((U.t_mem hd j).1 (lJ a) : _)
  have hc := ArtinAllFieldsProofs.SmoothAdjoinEquations.cc_notMem (e := e) q h0 ht
  have cb : Yt.comap f = ordinaryBlockComponent O D := U.comap_blockMap hn st not_false fun _ _ _ a => a.elim
  have cb' : Yt.comap f' = ordinaryBlockComponent O D := et ▸ U.comap_blockMap hn' st' not_false fun _ _ _ a => a.elim
  have cJ : J.comap f = ordinaryBlockComponent O D := le_antisymm ((Ideal.comap_mono lJ).trans cb.le)
    ((U.comap_blockMap hn (𝔠 := blk D b) ⟨fun _ _ _ => rfl, fun _ a => a.elim⟩ not_false fun _ _ _ a => a.elim).ge.trans (Ideal.comap_mono y1))
  have hV' : IsLocal V (ordinaryBlockComponent O D) := { hV with flatAt := hV.flat }
  have fg := (hV'.flat_galois U hn N h0 (fun j _ _ => ht j) cJ.le).2
  have fg' := (hV'.flat_galois U hn' N' (fun a => h0 (by simpa using a))
    (fun j _ _ a => ht j (by rwa [Ideal.mem_comap, ArtinAllFieldsProofs.SmoothAdjoinEquations.turn_t] at a)) ((Ideal.comap_mono lJ').trans cb'.le)).2
  have fw : f (uB O D).w = P.w := congrArg (fun P : Blk D _ => P.w) (map_blockMap hn)
  have z : tIdeal O D (k + k + 1) ∅ = ⊥ := Ideal.span_eq_bot.2 fun _ ⟨j, a, _⟩ => a.elim
  have s₀ := U.smooth_block hn (U.nice_all hb N) h0 (fun j _ _ => ht j) (Z := ∅) (z ▸ bot_le)
  rw [z, sup_bot_eq] at s₀
  set I := blockTriangularIdeal O D (k + k + 1) b S ⊔ (blks O D).map f
  have l : I ≤ (blk D b).locus 𝔶 S := by
    have a := U.nice hb
    refine sup_le (ArtinAllFieldsProofs.SmoothAdjoinEquations.blockTriangular_le_all.trans a.ge) (Ideal.map_le_iff_le_comap.2 ?_)
    rw [U.comap_blockMap hn (𝔠 := blk D b) ⟨fun _ _ _ => rfl, fun _ a => a.elim⟩ not_false fun _ _ _ a => a.elim, ← hV.one]
    exact hV.ge 1
  have hq : ArtinAllFieldsProofs.SmoothAdjoinEquations.eqs O D k e ⊆ J := by
    rintro _ ⟨v, hv, g, i, j, rfl⟩
    have a := congrFun₂ (ArtinAllFieldsProofs.SmoothAdjoinEquations.conj_blocks (ArtinAllFieldsProofs.SmoothAdjoinEquations.ep O D k e v) (ArtinAllFieldsProofs.SmoothAdjoinEquations.MM O D k v g)).2.1 i j
    rw [← ArtinAllFieldsProofs.SmoothAdjoinEquations.map_turn_eq_shift_conj hv g] at a
    rw [← a]
    refine y2 ?_
    rw [ArtinAllFieldsProofs.SmoothAdjoinEquations.MM, toMat_apply]
    exact Ideal.mul_mem_left _ _ (ArtinAllFieldsProofs.SmoothAdjoinEquations.fl_entry_mem_of_lt U hb' { U.nice hb' with ge := le_rfl } (by rw [ArtinAllFieldsProofs.SmoothAdjoinEquations.lo_val, ArtinAllFieldsProofs.SmoothAdjoinEquations.hi_val]; omega))
  set I' := I ⊔ Ideal.span (ArtinAllFieldsProofs.SmoothAdjoinEquations.eqs O D k e)
  have m : I' ≤ J := sup_le (l.trans y1) (Ideal.span_le.2 hq)
  have : IsCNL (𝒰 O D.K (k + k + 1) ⧸ I) := by
    have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective
      ((le_sup_left.trans le_sup_left : sols O (k + k + 1) S ≤ I)))
    exact Ser.isCompleteNoetherianLocal_series_quotient fun a => q.ne_top (top_le_iff.1 (a ▸ (l.trans y1)))
  have sm : SmoothAt f (blks O D) I' J := ArtinAllFieldsProofs.SmoothAdjoinEquations.adjoin s₀ le_sup_left m fun lf F zz =>
    ArtinAllFieldsProofs.SmoothAdjoinEquations.exists_move U hb N h h0 ht hq l (le_sup_left.trans le_sup_left) m F zz
  have tri : blockTriangularIdeal O D (k + k + 1) b S ≤ I' := le_sup_left.trans le_sup_left
  have flip (G : Ideal (𝒰 O D.K (k + k + 1))) (gI : I' ≤ G) (gJ : G ≤ J) (cancel : ∀ u ∉ J, ∀ x, u * x ∈ G → x ∈ G) :=
    ArtinAllFieldsProofs.SmoothAdjoinEquations.flip_le (e := e) h (tri.trans gI) (fun _ a => gI (Ideal.mem_sup_right (Ideal.subset_span a)))
      (fun a => q.ne_top (top_le_iff.1 (a ▸ gJ))) cancel q hc ht
  have key (W : Ideal (𝔹 O D)) (lW : I' ⊔ W.map f ≤ J) :
      (blockTriangularIdeal O D (k + k + 1) (k + 1 + b) S ⊔ W.map f').map T ≤ sat (I' ⊔ W.map f) J := by
    obtain ⟨a, c⟩ := flip _ (le_sup_left.trans (le_sat q)) (sat_le q lW le_rfl) fun u hu x m => ArtinAllFields.EF.Smo.sat_cancel (pr := q) hu m
    rw [Ideal.map_sup]
    refine sup_le a (Ideal.map_le_iff_le_comap.2 (Ideal.map_le_iff_le_comap.2 fun x hx => ?_))
    have := add_mem (c x) (le_sat q (Ideal.mem_sup_right (Ideal.mem_map_of_mem f hx) : f x ∈ I' ⊔ W.map f))
    rwa [sub_add_cancel] at this
  have l1 : I' ⊔ (ordinaryBlockComponent O D).map f ≤ J := sup_le m (Ideal.map_le_iff_le_comap.2 cJ.ge)
  have push {X : Ideal (𝒰 O D.K (k + k + 1))} {G : Ideal (𝒰 O D.K (k + k + 1))} (a : X.map T ≤ sat G J) :
      (sat X (J.comap T)).map T ≤ sat G J := by
    refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    obtain ⟨u, hu, hx⟩ := (mem_sat (q.comap T)).1 hx
    exact ArtinAllFields.EF.Smo.sat_cancel (pr := q) (u := T u) hu (by simpa using a (Ideal.mem_map_of_mem T hx))
  have eq : sat (I' ⊔ (ordinaryBlockComponent O D).map f) J = J := by
    refine le_antisymm (sat_le q l1 le_rfl) ?_
    have e1 := (hV'.ribbon U hn).one
    have e1' := (hV'.ribbon U hn').one
    rw [fg 1, hV.one] at e1
    rw [fg' 1, hV.one] at e1'
    refine (rg.sat_eq q (sup_le y1 (Ideal.map_le_iff_le_comap.2 y2)) lJ).ge.trans ((sat_mono (sup_le ?_ ?_) le_rfl).trans (ArtinAllFieldsProofs.SmoothAdjoinEquations.sat_sat q))
    · rw [← e1]; exact sat_mono (sup_le_sup_right tri _) le_rfl
    · rw [← e1']; exact push (key _ l1)
  have R := (sm.ribbon hV.toIsRibbon hV.ge (cJ.symm ▸ hV.flat) (eq.symm ▸ q)).1
  rw [eq, fw] at R
  refine ⟨_, R, fun m' => sup_le ((fg m').le.trans (sat_mono (sup_le_sup_right tri _) le_rfl)) ?_⟩
  rw [fg' m']
  rcases Nat.eq_zero_or_pos m' with rfl | pos
  · rw [show sat (I' ⊔ (V 0).map f) J = ⊤ from R.zero]; exact le_top
  · refine push (key _ ((sup_le_sup_left (Ideal.map_mono ((hV.anti pos).trans hV.one.le)) _).trans l1))
end IsLocal
end ArtinAllFields.EF.RankInduction₂
