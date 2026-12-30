import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.BlockInclusion
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Part02
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd MeasureTheory
open PeriodBoundJetGap.Gap (WOn)
namespace Kx
section
variable {A : Arith} {ι ν : Type} [Fintype ι] [Fintype ν] {I I' : Finset Name} {S : A.M.Sub ι} {d : ι → ℕ}
theorem mono (h : WOn I S) (le : I ⊆ I') : WOn I' S := Word.mono (𝒰 := stepsOn LeveledPartitionParty.Plus A.F I) (𝒱 := stepsOn LeveledPartitionParty.Plus A.F I')
  (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.mono_set le, e⟩) h
theorem w_rn {g : GG Name} (r : ∀ x : LeveledPartitionParty Name, x.IsOn I → (x.move g.1).IsOn I') (w : WOn I S) : WOn I' (rn (W := A.toLeveledPartitionPartyModel) g S) :=
  (A.act.hom g).word (𝒰 := stepsOn LeveledPartitionParty.Plus A.F _) (fun _ ⟨x, b, hx, hI, e⟩ => .gen ⟨_, b, hx.move g.2, r x hI, e ▸ A.act_F g x b hx⟩) w
theorem word_on_piece (w : WOn I S) (c) : WOn I (pc (W := A.toLeveledPartitionPartyModel) d c S) := (Word.inf w (.comap _ (.bot _))).map _
theorem w_sup {f : ν → A.M.Sub ι} (w : ∀ q, WOn I (f q)) : WOn I (⨆ q, f q) := by
  rw [← Finset.sup_univ_eq_iSup]; exact Word.finsetSup _ fun q _ => w q
theorem length_inf_pow_eq_mul {U : A.M.Sub Unit} (h : Disjoint I I') (w : WOn I S) (w' : WOn I' U) : lg (S ⊓ U.pow ι) = lg S * lg U := by
  rw [← A.prod I I' h _ _ w w', ← length_comap_reindex (W := A.toLeveledPartitionPartyModel) (Equiv.prodPUnit ι)]
  refine congrArg _ (Sub.ext fun v => ?_)
  rw [Sub.tens, Sub.mem_comap_selection_iff]
  refine and_congr ⟨fun a => Sub.mem_pi.2 fun _ => a, fun a => Sub.mem_pi.1 a ()⟩ (Sub.mem_pow.trans (Iff.trans (forall_congr' fun i => ?_) Sub.mem_pi.symm))
  refine iff_of_eq (congrArg (· ∈ U.1) (funext fun _ => ?_))
  refine ((act_apply _ _ _).trans ((Finset.sum_eq_single (i, ()) (fun q _ n => ?_) (by simp)).trans ?_)).symm
  · rw [if_neg fun e => n (Prod.ext (congrArg Prod.snd e).symm rfl), zero_smul]
  · exact (congrArg (· • _) (if_pos rfl)).trans (one_smul _ _)
theorem length_eq_sum_pieces (S : A.M.Sub ι) {n} (h : ∀ a, d a < n) : lg S = ∑ c ∈ Finset.range n, lg (pc (W := A.toLeveledPartitionPartyModel) d c S) := by
  have := Finset.sum_range_sub' (fun c => lg (S ⊓ zr A.toLeveledPartitionPartyModel (d · < c))) n
  rw [inf_eq_left.2 fun _ _ => mem_vanishingSub.2 fun _ h => absurd h (Nat.not_lt_zero _),
    le_bot_iff.1 (inf_le_right.trans fun x hx => funext fun a => mem_vanishingSub.1 hx a (h a) : S ⊓ _ ≤ ⊥), length_bot₂, sub_zero] at this
  refine this.symm.trans (Finset.sum_congr rfl fun n _ => sub_eq_of_eq_add ?_)
  have e : S ⊓ zr A.toLeveledPartitionPartyModel (d · < n) ⊓ zr A.toLeveledPartitionPartyModel (d · = n) = S ⊓ zr A.toLeveledPartitionPartyModel (d · < n + 1) := Sub.ext fun x => by
    simp only [Sub.coe_inf, Submodule.mem_inf, mem_vanishingSub, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, and_assoc]
  exact e ▸ length_eq_map_add_ker _ _
theorem piece_graded (c) : pc (W := A.toLeveledPartitionPartyModel) d c S ≤ grS (W := A.toLeveledPartitionPartyModel) d 1 S ∧
    (grS (W := A.toLeveledPartitionPartyModel) d 1 S).map (pj ℚ (d · = c)) ≤ pc (W := A.toLeveledPartitionPartyModel) d c S := by
  constructor
  · by_cases x : ∃ a, d a = c
    · obtain ⟨a, rfl⟩ := x
      exact (A.act.one _ _).ge.trans (le_grS (ρ := 1) a)
    · exact (graded_piece_le_vanishing.trans fun y hy => funext fun a => mem_vanishingSub.1 hy a fun e => x ⟨a, e⟩ : _ ≤ ⊥).trans bot_le
  · refine Sub.map_le_iff.2 (iSup_le fun a => (A.act.one _ _).trans_le fun y hy => Sub.mem_comap.2 ?_)
    have z := mem_vanishingSub.1 (graded_piece_le_vanishing hy)
    by_cases e : d a = c
    · subst e
      convert hy using 1
      funext i; rw [act_projection_apply (W := A.toLeveledPartitionPartyModel)]; split_ifs with u; exacts [rfl, (z i u).symm]
    · convert Submodule.zero_mem _ using 1
      funext i; rw [act_projection_apply (W := A.toLeveledPartitionPartyModel)]; split_ifs with u; exacts [z i (u ▸ Ne.symm e), rfl]
theorem length_graded_meet_of_disjoint (h : Disjoint I I') (w : WOn I S) {U : ℕ → A.M.Sub Unit} (w' : ∀ c, WOn I' (U c)) {n} (l : ∀ a, d a < n) :
    lg (grS (W := A.toLeveledPartitionPartyModel) d 1 S ⊓ HarderNarasimhan.directSumSub fun a => U (d a)) = ∑ c ∈ Finset.range n, lg (pc (W := A.toLeveledPartitionPartyModel) d c S) * lg (U c) := by
  refine (length_eq_sum_pieces _ l).trans (Finset.sum_congr rfl fun c _ => (congrArg _ (le_antisymm (le_inf ?_ fun y hy => ?_) ?_)).trans (length_inf_pow_eq_mul h (word_on_piece w c) (w' c)))
  · exact (Sub.map_mono _ (inf_le_left.trans inf_le_left)).trans (piece_graded c).2
  · obtain ⟨x, hx, -, e⟩ := mem_gradedPiece.1 hy
    refine Sub.mem_pow.2 fun a => ?_
    rw [e]; split_ifs with u
    exacts [u ▸ (mem_subobjectDirectSum_iff (W := A.toLeveledPartitionPartyModel)).1 hx.2 a, Submodule.zero_mem _]
  · refine le_gradedPiece₂ (le_inf (inf_le_left.trans (piece_graded c).1) fun y hy => (mem_subobjectDirectSum_iff (W := A.toLeveledPartitionPartyModel)).2 fun a => ?_) (inf_le_left.trans graded_piece_le_vanishing)
    by_cases u : d a = c
    · exact u ▸ Sub.mem_pow.1 hy.2 a
    · rw [mem_vanishingSub.1 (graded_piece_le_vanishing hy.1) a u]; exact Submodule.zero_mem _
theorem height_restriction_le {dg : Degree A} {L : Type} [Field L] [NumberField L] {C C' c H : ℝ} (T : TauLaws dg) (H' : HtLaws dg C') (F : FieldLaws dg C' L)
    (u : Wa.Bud L ι c H) {x : ι → A.M.Sub Unit} (k : ∀ a, A.Word (x a) ∧ -dg.deg (x a) ≤ C * H) :
    A.Word (HarderNarasimhan.directSumSub fun p => x p.1 : A.M.Sub (ι × B L)) ∧
      HeightForForm dg (HarderNarasimhan.directSumSub fun p => x p.1 : A.M.Sub (ι × B L)) (EmbeddingNormSqForm L ι) ≤ (C + C' * (2 * c)) * (H * card (ι × B L)) := by
  have w' : A.Word (HarderNarasimhan.directSumSub x : A.M.Sub ι) := by
    rw [subobjectDirectSum_eq_pi_map (W := A.toLeveledPartitionPartyModel)]; exact Arith.word_map _ (Arith.word_pi fun a => (k a).1)
  have h1 := F.upper _ _ _ u.small w'
  have h2 := mul_le_mul_of_nonneg_left u.errorTerm_le_two_mul (zero_le_one.trans H'.one_le)
  have h3 := mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ => (k a).2) (Nat.cast_nonneg (card (B L)))
  rw [T.deg_dsum _ fun a => (k a).1] at h1
  rw [Finset.sum_neg_distrib, nsmul_eq_mul, Finset.card_univ] at h3
  rw [GK.directSum_eq_extension]
  refine ⟨Arith.word_pi fun _ => w', ?_⟩
  have h5 : (card (ι × B L) : ℝ) = card ι * card (B L) := by rw [card_prod]; push_cast; rfl
  rw [add_mul]; nth_rw 1 [h5]; linarith
end
variable {A : Arith} {b : Base} {F : Fld} {dg : Degree A} (W : BoundedHeightWordSystem dg b F) {I I' : ℕ → Finset Name} {ι κ : ExponentialSizeIndexSets b}
def gI (I : ℕ → Finset Name) (ι : ExponentialSizeIndexSets b) : Grad b.U (W.L.T ι) where
  Low _ j := {x | WOn (I j) (W.L.e x)}
  ends := ⟨0, .of_forall fun j => ⟨by change WOn _ _; rw [TopHomClass.map_top]; exact Word.top _, by change WOn _ _; rw [BotHomClass.map_bot]; exact .bot _⟩⟩
  lat _ _ := ⟨0, .of_forall fun j x a y c => ⟨by change WOn _ _; rw [W.L.e_sup]; exact .sup a c, by change WOn _ _; rw [W.L.e_inf]; exact .inf a c⟩⟩
theorem on_eq : LimitsOfWordsOn W I ι = St ((gI W I ι).K (W.L.U ι)) := Set.ext fun x => forall_congr' fun c =>
  ⟨fun ⟨u, e, h⟩ => ValLat.subset_cl _ ⟨u, 0, e, h⟩, fun h => by
    obtain ⟨y, e⟩ := (W.L.U ι).surj (x.step c)
    choose a ha hd using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
    choose u _ k hu using ha
    obtain ⟨m, t, p⟩ := exists_diag b.U b.le (fun n j => WOn (I j) (W.L.e (u n j)) ∧ ValLat.d1 (y j) (u n j) < 1 / ((n : ℝ) + 1)) fun n =>
      (hu n).and (((W.L.U ι).tendsto_d1 _ _).eventually_lt_const (by rw [e, k]; exact hd n))
    exact ⟨fun j => u (m j) j, (e.symm.trans (ValLat.eq_of_d1 (tendsto_nhds_unique ((W.L.U ι).tendsto_d1 _ _) (squeeze_zero'
      (.of_forall fun _ => ValLat.d1_nonneg _ _) (p.mono fun j p => (p _ le_rfl).2.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp t))))).symm, p.mono fun j p => (p _ le_rfl).1⟩⟩
theorem on_map {f : LengthPreservingMonotoneMap (W.L.N ι) (W.L.N κ)} {g : ∀ j, W.L.T ι j → W.L.T κ j} (e : ∀ x, f.f ((W.L.U ι).cls x) = (W.L.U κ).cls fun j => g j (x j))
    (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ x, WOn (I j) (W.L.e x) → WOn (I' j) (W.L.e (g j x))) {x} (h : x ∈ LimitsOfWordsOn W I ι) : f.fil x ∈ LimitsOfWordsOn W I' κ :=
  fun c => let ⟨u, k, p⟩ := h c; ⟨_, (e u).symm.trans (congrArg _ k), (p.and l).mono fun _ a => a.2 _ a.1⟩
theorem on_op {θ : Mat F.L κ ι} (q : IsQuasiIsomorphism₂ θ) {x} (h : x ∈ LimitsOfWordsOn W I ι) : W.L.op θ x ∈ LimitsOfWordsOn W I κ :=
  W.L.op_eq q ▸ on_map W (W.L.op_cls θ q) (.of_forall fun _ _ a => W.L.e_mp _ _ ▸ Word.map _ a) h
theorem _root_.JetModuleSystems.exists_mem_limitsOfWordsOn (x : W.L.X ι) : ∃ I, x ∈ LimitsOfWordsOn W I ι := by
  choose y hy _ hd using fun n : ℕ => x.exists_finite_steps (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨f, hf⟩ := (Set.countable_iUnion fun n => (hy n).countable).exists_eq_range ⟨_, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  choose u e w using fun n => GB.rep_w W (f n)
  choose J hJ using fun n j => PeriodBoundJetGap.Gap.Bn.word_on (w n j)
  refine ⟨fun j => (Finset.range (j + 1)).biUnion (J · j), (on_eq W ▸ St_closed : IsClosed (LimitsOfWordsOn W _ ι)).mem_of_tendsto
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)) (.of_forall fun n c => ?_)⟩
  obtain ⟨k, hk⟩ := hf.le (Set.mem_iUnion.2 ⟨n, c, rfl⟩)
  exact ⟨u k, (e k).trans hk, mem_of_superset (b.le (eventually_ge_atTop k)) fun j l =>
    mono (hJ k j) (Finset.subset_biUnion_of_mem (J · j) (Finset.mem_range.2 (Nat.lt_succ_of_le l)))⟩
theorem inner_graded_eq_zero_of_disjoint {j} {d : ι.ι j → ℕ} {z : ι.ι j → A.M.F} {I I'} (h : Disjoint I I') (f : ∀ a a', d a = d a' → z a = z a')
    (w' : ∀ a, (z a).mean = 0 ∧ ∀ c, WOn I' ((z a).step c)) {u : W.L.T ι j} (w : WOn I (W.L.e u)) :
    ip (Fil.ind ((W.L.grV ι j d 1).f u)) ((W.L.dsV ι j).fil (FamT.toFil _ z)) = 0 := by
  let Z : ℕ → A.M.F := fun c => z (Function.invFun d c)
  have e : ∀ a, z a = Z (d a) := fun a => f _ _ (Function.invFun_eq ⟨a, rfl⟩).symm
  obtain ⟨n, l⟩ : ∃ n, ∀ a, d a < n := ⟨_, fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))⟩
  have k : ∀ c, val ((W.L.grV ι j d 1).f u ⊓ ((W.L.dsV ι j).fil (FamT.toFil _ z)).step c) - (if c ≤ 0 then val ((W.L.grV ι j d 1).f u) else 0) =
      ∑ i ∈ Finset.range n, (card (ι.ι j × B (F.L j)) : ℝ)⁻¹ * lg (pc (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) i (W.L.e u)) *
        (val (⊤ ⊓ (Z i).step c) - if c ≤ 0 then val (⊤ : A.M.Sub Unit) else 0) := fun c => by
    have r : W.L.e ((W.L.grV ι j d 1).f u ⊓ ((W.L.dsV ι j).fil (FamT.toFil _ z)).step c) =
        grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) 1 (W.L.e u) ⊓ HarderNarasimhan.directSumSub fun p => (Z (d p.1)).step c :=
      (W.L.e_inf _ _).trans (congrArg₂ _ (W.L.e_gr _ _ _ fun _ _ _ => rfl) ((W.L.lattice_directSum_eq fun a => (z a).step c).trans
        (congrArg _ (funext fun p => congrArg (Fil.step · c) (e p.1)))))
    rw [LengthPreservingMonotoneMap.hv, W.L.val_e, W.L.val_e, r, length_graded_meet_of_disjoint h w (U := fun i => (Z i).step c) (fun _ => (w' _).2 c) fun p => l p.1,
      length_eq_sum_pieces (d := fun p => d p.1) (W.L.e u) fun p => l p.1]
    simp only [top_inf_eq, val_eq_length, show lg (⊤ : A.M.Sub Unit) = 1 from A.mass, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    split_ifs <;> simp
  rw [Fil.inner_ind_eq_integral₂, funext k, integral_finset_sum _ fun i _ => (Fil.integrable_val_inf_step _ _).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, ← Fil.inner_ind_eq_integral₂, Fil.ind_top, Fil.inner_const_left, (w' _).1, mul_zero, mul_zero]
theorem pieces {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ν : ExponentialSizeIndexSets b} {d : ∀ j, ν.ι j → ℕ}
    (i : ∀ j, Function.Injective (d j)) {u y} (e : (S.U (ι.mul ν)).cls u = (um (S.U ι) (S.U _) fun j => S.cpV ι ν j ((1 : Rg G ν) j)).f y) :
    ∀ᶠ q in most ν, ((S.U ι).cls fun j => S.e.symm (Sub.comap (inB (R j) (ι.ι j) (q j)) (S.e ((S.gV ι d j).f (u j))))) = y := by
  obtain ⟨y, rfl⟩ := (S.U ι).surj y
  have a : ∀ j, (S.cpV ι ν j ((1 : Rg G ν) j)).f (y j) = (S.piV ι ν j).f fun _ => y j := fun j => by
    apply S.ext'; rw [S.embed_copies_one_eq_pi, S.e_pi']
  have a' : ∀ j, ((S.piV ι ν j).f fun q => S.e.symm (Sub.comap (inB (R j) (ι.ι j) q) (S.e ((S.gV ι d j).f (u j))))) = (S.gV ι d j).f (u j) :=
    fun j => by
      refine S.ext' ((S.e_pi' _).trans ?_)
      have := pi_comap_blockInclusion_gradedTranslateSubmodule (ι := ι.ι j) (α := S.a j) (i j) (S.e (u j))
      rw [← UltrafilterModuleSystem.embed_blockGraded_eq_gradedTranslateSubmodule] at this
      exact (congrArg Sub.pi (funext fun q => S.e.apply_symm_apply _)).trans this
  have c := congrArg (um (S.U _) (S.U _) (S.gV ι d)).f e
  simp only [ultraproductMap_class, a, UltrafilterModuleSystem.blockGraded_pi] at c
  have k : (S.pl fun j q => S.e.symm (Sub.comap (inB (R j) (ι.ι j) q) (S.e ((S.gV ι d j).f (u j))))) = S.pl fun j _ => y j := by
    simp only [UltrafilterModuleSystem.pl, a']; exact c
  exact ((UltrafilterModuleSystem.productClass_le_iff.1 k.le).and (UltrafilterModuleSystem.productClass_le_iff.1 k.ge)).mono fun _ a => le_antisymm a.1 a.2
theorem of_copy₂ (m : LevelwiseModuleStructure W.L) {ν : ExponentialSizeIndexSets b} {x} (h : W.L.cp (ν := ν) 1 x ∈ LimitsOfWordsOn W I _) : x ∈ LimitsOfWordsOn W I ι := fun c => by
  obtain ⟨u, e, w⟩ := h c
  obtain ⟨q, k⟩ := (pieces m.ms (d := fun j q => equivFin _ q) (fun j => Fin.val_injective.comp (equivFin _).injective) e).exists
  refine ⟨_, k, w.mono fun j w => ?_⟩
  refine ((m.ε_e _).symm.trans ((congrArg _ (m.e.apply_symm_apply _)).trans (((m.mo j).ε_comap _ _).trans (congrArg _ ((m.ε_e _).trans
    (W.L.e_gr _ _ _ fun _ _ _ => rfl)))))).symm.subst (motive := WOn (I j)) ?_
  exact Word.comap _ (w_sup fun a => (A.act.one _ _).symm.subst (motive := WOn (I j)) (word_on_piece w _))
theorem low {H} {z : ∀ j, ι.ι j → A.M.F} {C : ℝ} (h : Bud b H) (t : Tight (fun _ => A.toLeveledPartitionPartyModel) z)
    (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ a c, A.Word ((z j a).step c) ∧ -dg.deg ((z j a).step c) ≤ C * H j) : W.L.par z ∈ W.K H ι := fun a => by
  obtain ⟨T, ⟨C', H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨c, hc⟩ := (GK.eventually_size_bound_atTop W.small ι).exists
  refine (W.L.U ι).lim_step (W.L.ui t) a ▸ biInf_mem ((W.g H ι).top _) fun s => ValLat.subset_cl _ ⟨_, C + C' * (2 * c), rfl, ?_⟩
  exact (hc.and l).mono fun j k => (GK.low W h).2 ((W.L.lattice_directSum_eq fun a => (z j a).step s).symm.subst
    (motive := fun S => A.Word S ∧ HeightForForm dg S (EmbeddingNormSqForm (F.L j) (ι.ι j)) ≤ _) (height_restriction_le T H' (Fl _) (GK.heightBound_mono k.1 le_rfl (GK.H_le h j).1) fun a => k.2 a s))
theorem par {z : ∀ j, ι.ι j → A.M.F} (t : Tight (fun _ => A.toLeveledPartitionPartyModel) z) (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ a c, WOn (I j) ((z j a).step c)) :
    W.L.par z ∈ LimitsOfWordsOn W I ι := by
  rw [on_eq]
  intro a
  refine (W.L.U ι).lim_step (W.L.ui t) a ▸ biInf_mem ((gI W I ι).top _) fun s => ValLat.subset_cl _ ⟨_, 0, rfl, l.mono fun j k => ?_⟩
  refine (W.L.lattice_directSum_eq fun a => (z j a).step s).symm.subst (motive := WOn (I j)) ?_
  rw [subobjectDirectSum_eq_pi_map (W := A.toLeveledPartitionPartyModel)]; exact Word.map _ (Word.pi fun a => k a.1 s)
theorem prod {d : ∀ j, ι.ι j → ℕ} {z : ∀ j, ι.ι j → A.M.F} (t : Tight (fun _ => A.toLeveledPartitionPartyModel) z)
    (l : ∀ᶠ j in (b.U : Filter ℕ), Disjoint (I j) (I' j) ∧ (∀ a a', d j a = d j a' → z j a = z j a') ∧
      ∀ a, (z j a).mean = 0 ∧ ∀ c, WOn (I' j) ((z j a).step c)) {x} (h : x ∈ LimitsOfWordsOn W I ι) : ip (W.L.gr d 1 x) (W.L.par z) = 0 := by
  have k : ∀ u, (∀ᶠ j in (b.U : Filter ℕ), WOn (I j) (W.L.e (u j))) →
      ip (Fil.ind ((um (W.L.U ι) (W.L.U ι) fun j => W.L.grV ι j (d j) 1).f ((W.L.U ι).cls u))) (W.L.par z) = 0 := fun u w => by
    rw [ultraproductMap_class, ← ((W.L.U ι).lim_ind _).2]
    exact tendsto_nhds_unique ((W.L.U ι).tendsto_inner_lim ((W.L.U ι).lim_ind _).1 (W.L.ui t))
      (tendsto_const_nhds.congr' ((w.and l).mono fun j a => (inner_graded_eq_zero_of_disjoint W a.2.1 a.2.2.1 a.2.2.2 a.1).symm))
  have z0 := k ⊤ (.of_forall fun j => by rw [Pi.top_apply, TopHomClass.map_top]; exact Word.top _)
  rw [(W.L.U ι).cls_top, LengthPreservingMonotoneMap.ht, Fil.ind_top, Fil.inner_const_left, one_mul] at z0
  refine (Fil.inner_eq_integral_steps₂ _ _).trans (integral_eq_zero_of_ae (.of_forall fun c => ?_))
  obtain ⟨u, e, w⟩ := h c
  have := k u w
  rw [e] at this
  exact (congrArg₂ (fun a c' => a - if c ≤ 0 then c' else 0) this z0).trans (by simp)
theorem of_op {θ : Mat F.L κ ι} (q : IsQuasiIsomorphism₂ θ) {x} (h : W.L.op θ x ∈ LimitsOfWordsOn W I κ) : x ∈ LimitsOfWordsOn W I ι := by
  obtain ⟨φ, q', n, -⟩ := q.inv
  have := on_op W q' h
  rwa [← W.h.op_mul _ _ q' q, W.h.op_nr _ _ IsQuasiIsomorphism₂.one n, W.h.op_one] at this
theorem cn : IsClosedUnderAddSmul (LimitsOfWordsOn W I ι) ∧ IsClosed (LimitsOfWordsOn W I ι) := by rw [on_eq]; exact ⟨Grad.cn _ _, St_closed⟩
end Kx
open Kx in
theorem height_comparison_holds : FirstFoundationStatement := fun _ _ _ _ W m _ =>
  { low := fun _ _ _ _ => low W
    cn := fun _ _ => cn W
    mono := fun _ _ _ l _ h c => let ⟨u, e, p⟩ := h c; ⟨u, e, (p.and l).mono fun _ a => mono a.1 a.2⟩
    par := fun _ _ _ => par W
    op := fun _ _ _ _ _ q => ⟨of_op W q, on_op W q⟩
    ren := fun I I' ι ν d ρ s E f l x h => ⟨on_map W (ultraproductMap_class _ _ _) (l.mono fun j l y w => by
        rw [W.L.e_gr _ _ _ (f j)]; exact w_sup fun a => w_rn (l.1 _ (l.2.1 _)) (word_on_piece w _)) h,
      on_map W (ultraproductMap_class _ _ _) (l.mono fun j l y w => by rw [W.L.copies_apply_eq_pi]; exact Word.comap _ (Word.pi fun q => w_rn (l.1 _ (l.2.2 _)) w)) h⟩
    of_cp := fun _ _ _ _ => of_copy₂ W m
    prod := fun _ _ _ _ _ t l _ => prod W t l }

end JetModuleSystems
