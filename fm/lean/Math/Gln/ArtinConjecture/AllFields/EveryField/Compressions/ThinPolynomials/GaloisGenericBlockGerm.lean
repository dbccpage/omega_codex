import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericArcClosure
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.LocalDataSmoothness
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.GermDescent
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.VersalLevel.Codimension
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.UniversalSolutionMap
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.HartogsPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open scoped Classical

section
variable {R U : Type} [CommRing R] [CommRing U] {w : R} {C : ℕ → Ideal R} {I Y 𝔷 : Ideal R} {m : ℕ}

theorem isNoetherianRing_of_completeNoetherianLocal (_ : IsCNL R) : IsNoetherianRing R := inferInstance

theorem mem_fibre (q : 𝔷.IsPrime) {r} (h : r ∈ sat (.span {w} ⊔ I) 𝔷) : ∃ u ∉ 𝔷, ∃ s, u * r - w * s ∈ I := by
  obtain ⟨v, hv, e⟩ := (mem_sat q).1 h
  obtain ⟨a, c, hc, e⟩ := Ideal.mem_span_singleton_sup.1 e
  exact ⟨v, hv, a, by convert hc using 1; linear_combination -e⟩

theorem cut (h : IsRibbon w C Y) (q : 𝔷.IsPrime) (le : I ≤ C m) (hw : w ^ m ∈ I) (fib : Y ≤ sat (.span {w} ⊔ I) 𝔷) (no : IsNoetherianRing (R ⧸ I)) :
    ∃ f ∉ 𝔷, ∀ r ∈ C m, f * r ∈ I := by
  refine (FlaggedLoci.exists_denom q no).imp fun f => And.imp_right fun H r hr => H r ?_
  have key (j) (l : j ≤ m) : ∃ u ∉ 𝔷, ∃ s, u * r - w ^ j * s ∈ I := by
    induction j with
    | zero => exact ⟨1, q.one_notMem, r, by simp⟩
    | succ j ih =>
      obtain ⟨u, hu, s, e⟩ := ih (by omega)
      obtain ⟨v, hv, a, k⟩ := mem_fibre q (fib (h.one.le ((h.pow_mul j 1 s).1 (h.anti l (((C m).sub_mem_iff_right ((C m).mul_mem_left u hr)).1 (le e))))))
      exact ⟨_, q.mul_notMem hv hu, a, by convert I.add_mem (I.mul_mem_left v e) (I.mul_mem_left (w ^ j) k) using 1; ring⟩
  obtain ⟨u, hu, s, e⟩ := key m le_rfl
  exact (mem_sat q).2 ⟨u, hu, (I.sub_mem_iff_left (I.mul_mem_right s hw)).1 e⟩

theorem exists_codim (f : U →+* R) (_ : IsNoetherianRing (R ⧸ Y)) (y : Y.IsPrime) (q : 𝔷.IsPrime) (l : Y ≤ 𝔷) (c : codim (Y.comap f) (𝔷.comap f) ≤ 1) :
    ∃ 𝔵, Purity₃.Btw Y 𝔵 𝔷 ∧ codim Y 𝔵 ≤ 1 ∧ 𝔵.comap f = 𝔷.comap f := by
  by_cases e : 𝔷.comap f ≤ Y.comap f
  · obtain ⟨𝔵, B, -, k⟩ := Purity₃.VersalLevel.krull l (zero_mem _)
    exact ⟨𝔵, B, k, (Ideal.comap_mono B.le).antisymm (e.trans (Ideal.comap_mono B.ge))⟩
  obtain ⟨a, ha, na⟩ := SetLike.not_le_iff_exists.1 e
  obtain ⟨𝔵, B, m, k⟩ := Purity₃.VersalLevel.krull l (Ideal.mem_comap.1 ha)
  exact ⟨𝔵, B, k, Purity₃.VersalLevel.eq_of_codim ⟨y.comap f, le_rfl, Ideal.comap_mono B.ge⟩ ⟨B.prime.comap f, Ideal.comap_mono B.ge, Ideal.comap_mono B.le⟩ (q.comap f)
    (fun e => na (e.ge m)) c⟩
end

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b m : ℕ} {S : D.K.Lev} {𝔶 𝔮 : Ideal (𝒰 O D.K n)}
  {V : ℕ → Ideal (𝔹 O D)} {𝔷 𝔓 : Ideal (PlainUniversalRingEmpty O D n)}

variable (b 𝔷) in
structure IsWholeGenericBlock : Prop where
  le : b + 2 * D.b ≤ n
  prime : 𝔷.IsPrime
  blk : 𝔷.comap (blockP O D n b) ≤ genericBlockIdeal O D
  t : ∀ j, (uP O D Empty n).t (Summands₂.ed le j) ∉ 𝔷

theorem toK_block (le : b + 2 * D.b ≤ n) : blockP O D n b = (toK O D Empty n).comp (blockP O D n b) := by
  have e : (uB O D).map ((toK O D Empty n).comp (blockP O D n b)) = (uB O D).map (blockP O D n b) := by
    have k {B : Type} [CommRing B] (P : Pl D Empty n B) : P.toK.block D b = P.block D b := rfl
    rw [RealPair.map_block le, RealPair.map_blockP le, ← k, ← RealPair.map_toK_eq_toK]; rfl
  exact Ser.hom_ext (blockP O D n b) ((toK O D Empty n).comp (blockP O D n b)) fun a => by
    simpa only [RankInduction₂.Rep.blk_co_map, uB, RankInduction₂.Rep.blk_co_of] using congrArg (·.co a) e.symm

theorem blocky (h : RealPair.Onto b S 𝔓 𝔷) : IsWholeGenericBlock b (𝔷.comap (toK O D Empty n)) :=
  ⟨h.le, h.prime.comap _, by rw [Ideal.comap_comapₐ, ← toK_block h.le, h.blk], fun j => by rw [Ideal.mem_comap, JetLifting.f_t JetLifting.map_toK_eq_plain]; exact h.t j⟩

theorem block_mem {r} (h : r ∈ V m) : blockP O D n b r ∈ onC V S m n b := Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h)

section
variable (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D))
include hV

theorem pow_mem (le : b + 2 * D.b ≤ n) : (uP O D Empty n).w ^ m ∈ onC V S m n b := by
  have := block_mem (S := S) (n := n) (b := b) ((hV.pow_mul m 0 1).2 (by rw [hV.zero]; trivial))
  rwa [mul_one, map_pow, ArtinAllFieldsProofs.SmoothnessBaseChangeDescent.blockP_w le] at this

theorem IsWholeGenericBlock.fibre (h : IsWholeGenericBlock b 𝔷) (S m) : sat (conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S) 𝔷 ≤ sat (.span {(uP O D Empty n).w} ⊔ onC V S m n b) 𝔷 := by
  have q := h.prime
  have l : onC V S m n b ≤ sat (.span {(uP O D Empty n).w} ⊔ onC V S m n b) 𝔷 := le_sup_right.trans (le_sat q)
  have ps : plainSolutionIdeal O 0 D.K.G S ≤ onC V S m n b := le_sup_left.trans le_sup_left
  have he (v g j) : ((uP O D Empty n).c v g).e j ∈ onC V S m n b := ps (by
    simp only [plainSolutionIdeal, Ser.cut, Submodule.mem_iInf]; exact fun B _ _ _ f _ k => congrFun (k.c_e v g) j)
  refine LocalRingUniversalProperty.sat_sat q (sup_le (ps.trans l) (RealPair.blk_ideal_le h.le (RealPair.map_blockP h.le) (fun {r} t => ?_)
    (fun t => l (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span t)))) (fun v g j => l (he v g j))
    fun i k r => RealPair.sat_cancel q (𝔷.primeCompl.prod_mem fun j _ => ?_)))
  · obtain ⟨u, hu, s, e⟩ := hV.flatAt m r (hV.one.ge (RealPair.triB_le_ordB t))
    refine (mem_sat q).2 ⟨blockP O D n b u, fun m => hu (h.blk m), Ideal.mem_span_singleton_sup.2 ⟨blockP O D n b s, _, block_mem e, ?_⟩⟩
    rw [map_sub, map_mul, map_mul, ArtinAllFieldsProofs.SmoothnessBaseChangeDescent.blockP_w h.le, mul_comm, add_sub_cancel]
  · split; exacts [by rw [Summands₂.blockParameter_eq h.le]; exact h.t j, one_mem _]

theorem IsWholeGenericBlock.up (h : IsWholeGenericBlock b 𝔷) (U : IsUnobstructed₃ 𝔶 S) (ch : (p : PlainUniversalRingEmpty O D n) ∉ 𝔷) (N : RankInduction₂.Nice ((RankInduction₂.blk D b).locus 𝔶 S) 𝔮 𝔶) (l : 𝔮.comap (plainToLadder O D n) ≤ 𝔷) :
    FlatAt (uS O D.K n).w (galois V 𝔶 b S) 𝔮 := by
  refine (hV.flat_galois U h.le N (fun m => ch (l (by rwa [Ideal.mem_comap, map_natCast]))) (fun j a c m => h.t ⟨j - b, by omega⟩ (l ?_)) ?_).1
  · rwa [Ideal.mem_comap, JetLifting.f_t JetLifting.map_plainToLadder, show Summands₂.ed h.le ⟨j - b, by omega⟩ = j from Fin.ext (Nat.add_sub_cancel' a)]
  · rw [← ArtinAllFieldsProofs.SmoothnessBaseChangeDescent.plainToLadder_comp_blockP h.le, ← Ideal.comap_comapₐ]
    exact (Ideal.comap_mono l).trans h.blk
end

variable (U : IsUnobstructed₃ 𝔶 S) (ba : JetLifting.Based S) (N : RankInduction₂.Nice ((RankInduction₂.blk D b).locus 𝔶 S) 𝔮 𝔶)
include U ba N

theorem germ (k : 𝔮.comap (plainToLadder O D n) = 𝔷) (sm : SmoothAt (plainLocalToUniversal O D Empty n) (plainLocalIdeal O D 0 D.K.G) (plainSolutionIdeal O 0 D.K.G S) 𝔷) :
    ((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D n) ≤ sat (conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S) 𝔷 ∧ RegAt (((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D n)) 𝔷 := by
  have a := U.at_of_std (JetComparison.std_blk (b := b)); have M := U.nice a; have q := sm.prime
  have l₁ := JetComparison.parallelIdeal_le_comap_locus U (JetComparison.std_blk (b := b))
  have l₂ := (Ideal.comap_mono N.ge).trans k.le
  have av := (JetLifting.f_avoids JetLifting.map_plainToLadder).2 N.avoids; rw [k] at av
  have reg := LocalAtP.Lo.K.regAt_pall_of_avoids a.toValid id sm (le_sup_right.trans (l₁.trans l₂)) av
  have l := sat_le (M.prime.comap (plainToLadder O D n)) l₁ l₂
  obtain ⟨qG, eG⟩ := ba.prime reg.isPrime_sat ⟨_, le_rfl, reg.isPrime_sat, (sup_le_sup_left JetLifting.empty_cond_ideal_le _).trans (le_sat q), fun j m =>
    (U.t_mem a j).1 (by rw [← JetLifting.f_t JetLifting.map_plainToLadder]; exact l m)⟩
  have := (Ideal.comap_mono ((U.sat_eq a N).ge.trans (sat_le qG (JetLifting.all_le (le_sat q))
    (JetLifting.lifts_le.2 ⟨JetLifting.flag_le.trans (M.ge.trans N.ge), l.trans (Ideal.comap_mono N.ge)⟩)))).trans eG.le
  exact ⟨this, reg.congr (l₁.trans (le_sat q)) this⟩

theorem codim_one {Φ} (k : 𝔮.comap (plainToLadder O D n) = 𝔷) (H : InCodimOne ((RankInduction₂.blk D b).locus 𝔶 S) 𝔮 Φ) :
    InCodimOne (((RankInduction₂.blk D b).locus 𝔶 S).comap (plainToLadder O D n)) 𝔷 fun 𝔯 =>
      ∃ 𝔵 : Ideal _, RankInduction₂.Nice ((RankInduction₂.blk D b).locus 𝔶 S) 𝔵 𝔶 ∧ 𝔵.comap (plainToLadder O D n) = 𝔯 ∧ Φ 𝔵 := fun 𝔯 q ge le c => by
  have a := U.at_of_std (JetComparison.std_blk (b := b)); have M := U.nice a
  obtain ⟨qG, eG⟩ := ba.prime q (JetComparison.good_sheet U ((Ideal.comap_mono (JetComparison.sheet_le U)).trans ge))
  have l : JetLifting.lifts S 𝔯 ≤ 𝔮 := JetLifting.lifts_le.2 ⟨JetLifting.flag_le.trans (M.ge.trans N.ge), le.trans k.ge⟩
  rw [← eG] at c
  obtain ⟨𝔵, B, c, e⟩ := exists_codim (plainToLadder O D n).toRingHom (isNoetherianRing_of_completeNoetherianLocal (U.isCompleteNoetherianLocal_locus a)) M.prime qG
    ((U.sat_eq a N).ge.trans (sat_le qG (JetLifting.all_le ((JetComparison.parallelIdeal_le_comap_locus U JetComparison.std_blk).trans ge)) l)) c
  have l := B.le.trans l
  exact ⟨𝔵, ⟨B.prime, B.ge, l.trans N.le, fun v _ _ ne => (N.avoids v ne).imp fun _ => mt (l ·)⟩, e.trans eG, H 𝔵 B.prime B.ge l c⟩

end ArtinAllFields.EF.Rat.ThinPolynomials.HartogsPoints
