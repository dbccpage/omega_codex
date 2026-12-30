import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.IntegralMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Foundation

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri n2)
open PeriodBoundConeSystems.Sight Scale PP
namespace Y
variable {A : Arith} {dg : Degree A} {b : Base} {K : Type} [Field K] [NumberField K] {F : Fld} {S : PeriodBoundConeSystems.Sight b F} {W' : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b PeriodBoundConeSystems.Rat}
  (V : LV W' W₀ S) (W : BoundedHeightWordSystem dg b (cF K)) {σ : ∀ j, S.P j → K →+* ℂ} (pl : ∀ j, Places (σ j)) {ι κ ν : ExponentialSizeIndexSets b}
theorem card_le (S : PeriodBoundConeSystems.Sight b F) (ι : ExponentialSizeIndexSets b) (j) : (card (ι.ι j × B K) : ℝ) ≤ card (B K) * card (ι.ι j × S.P j × Bool) := by
  rw [card_prod, card_prod (ι.ι j), mul_comm]; push_cast
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (ι.pos j).le (Nat.one_le_cast.2 card_pos)) (Nat.cast_nonneg _)
include pl
theorem adm {x : ∀ j, A.M.Sub (ι.ι j × B K)} (h : ∀ᶠ j in (b.U : Filter ℕ), A.Word (x j)) : Adm (k := amb V.fit ι) fun j => redL (σ j) (x j) :=
  ⟨h.mono fun j e => ⟨e, embeddingForm_posDef, fun v => (le_mul_of_one_le_left (euclideanForm_nonneg _) one_le_two).trans (two_mul_euclideanForm_embedding_le (pl j) v)⟩,
    HasNegligibleMargin.of_bdd (s := sc V.fit ι) (.of_forall (card_le S ι))⟩
theorem exists_complexPlace_reduction (ι) : ∃ rd : LengthPreservingMonotoneMap (W.L.N ι) (V.Λ ι).W, (∀ x : ∀ j, W.L.T ι j, (∀ j, A.Word (W.L.e (x j))) →
    rd.f ((W.L.U ι).cls x) = (V.Λ ι).cls fun j => redL (σ j) (W.L.e (x j))) ∧ IsoOn (W.K S.et ι) rd.fil := by
  obtain ⟨-, ⟨C, H, FL⟩, hs⟩ := HeightLimitLattices.head.2.2.2 A dg
  have LL := fun s => (hs s).2
  have ad := adm V pl (ι := ι) (x := fun _ => ⊤) (.of_forall fun _ => Arith.word_top)
  obtain ⟨red, rv, rc, rl⟩ := (LL _).red (V.Λ ι) (fun j => redL (σ j) ⊤) (W.L.T ι) (W.L.N ι) (W.L.U ι) (fun j => W.L.e.toLatticeHom)
    (Ga.wd W ι) (fun j => C * mu (card (ι.ι j × B K))) ad (HasNegligibleMargin.mu ad.2 C) (.of_forall fun j => ⟨W.dense ι j, fun x hx => ⟨hx, by
      have e := (FL K).even _ (σ j) (W.L.e x) _ (pl j) (Ga.r_pos (S := S) j).le hx (Ga.stable W x)
      have e' : S.r j * card (ι.ι j × S.P j × Bool) * val x = S.r j * (2 * card (S.P j) / card (B K)) * lg (W.L.e x) := by
        have := Ga.cpos ι j
        rw [W.L.val_e]
        simp only [card_prod, card_bool]
        push_cast
        field_simp
      exact e' ▸ e⟩⟩)
  refine ⟨⟨red, rv, RkLat.eq_top_of_val (by rw [rv, Ga.mass_one LL V.Λ]; exact (Ga.mass_ultraproduct_eq_one (W.L.U ι) (Ga.mass_T W ι)).ge)⟩,
    fun x w => rc x (.of_forall w), isoOn_red _ ?_⟩
  rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
  simp only [Ga.low_iff] at hx hy
  obtain ⟨c₁, hc⟩ := GB.exists_eventually_size_bound W.small ι
  refine (rl x y ((hx.and hy).mono fun _ e => ⟨e.1.1, e.2.1⟩) fun ε hε => ?_).2
  filter_upwards [((Ga.to_et (fit := V.fit) ι).mul₀ ((|c| + |c'| + 4 * C * |c₁|) * card (B K))).eventually_le hε, hx, hy, hc] with j e a a' d
  have l₁ := (FL K).lower _ (W.L.e (x j ⊔ y j)) _ d.small ((Ga.wd W ι j).sup_mem a.1 a'.1)
  have l₂ := (FL K).lower _ (W.L.e (x j ⊓ y j)) _ d.small ((Ga.wd W ι j).inf_mem a.1 a'.1)
  have C0 := zero_le_one.trans H.one_le
  have n := Nat.cast_nonneg (α := ℝ) (card (ι.ι j × B K))
  have e0 := (Ga.et_pos (S := S) j).le
  have l₄ := mul_le_mul_of_nonneg_left (d.errorTerm_le_two_mul.trans (show _ ≤ 2 * |c₁| * (S.et j * card (ι.ι j × B K)) by
    have := b.ge j; gcongr; exacts [le_abs_self _, (S.et_ge j).1])) C0
  have l₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (card_le (K := K) S ι j) e0) (show 0 ≤ |c| + |c'| + 4 * C * |c₁| by positivity)
  refine le_trans ?_ e
  change HeightForForm dg (W.L.e (x j)) (EmbeddingNormSqForm _ _) + HeightForForm dg (W.L.e (y j)) (EmbeddingNormSqForm _ _) - HeightForForm dg (W.L.e (x j ⊔ y j)) (EmbeddingNormSqForm _ _) -
    HeightForForm dg (W.L.e (x j ⊓ y j)) (EmbeddingNormSqForm _ _) ≤ _
  linarith [a.2, a'.2, mul_le_mul_of_nonneg_right (le_abs_self c) (mul_nonneg e0 n), mul_le_mul_of_nonneg_right (le_abs_self c') (mul_nonneg e0 n)]
def rd (ι : ExponentialSizeIndexSets b) := (exists_complexPlace_reduction V W pl ι).choose
theorem reduction_class₂ {x : ∀ j, W.L.T ι j} (w : ∀ j, A.Word (W.L.e (x j))) :
    (rd V W pl ι).f ((W.L.U ι).cls x) = (V.Λ ι).cls fun j => redL (σ j) (W.L.e (x j)) := (exists_complexPlace_reduction V W pl ι).choose_spec.1 x w
theorem act_red {t : S.Mat κ ι} (θ : Mat (fun _ => K) κ ι) (h : Sight.Tame t) (o : Sight.Off t fun j p => (θ j).map (σ j p)) :
    IsQuasiIsomorphism₂ θ ∧ ∀ x, V.act t ((rd V W pl ι).fil x) = (rd V W pl κ).fil (W.S.op θ x) := by
  obtain ⟨-, ⟨C, H, FL⟩, hs⟩ := HeightLimitLattices.head.2.2.2 A dg
  have q : IsQuasiIsomorphism₂ θ := Ga.quasiIso_of_tame_of_rank_le (h.off o) fun _ _ => Ga.rank_map_le _ _
  refine ⟨q, fun x => ?_⟩
  rw [Ga.act_eq h, Ga.op_eq W q]
  refine Ga.fil_ext ((V.ac _ h).comp (rd V W pl ι)) ((rd V W pl κ).comp (W.L.opV θ q)) (fun z => ?_) x
  obtain ⟨x, rfl, w⟩ := GB.rep_w W z
  have w' : ∀ j, A.Word (W.L.e (W.L.mp (θ j) (x j))) := fun j => by rw [W.L.e_mp]; exact Arith.word_map _ (w j)
  change (V.ac _ h).f ((rd V W pl ι).f _) ≤ (rd V W pl κ).f ((W.L.opV θ q).f _)
  obtain ⟨u, u₁, u₂⟩ := V.ac_ex t h
  obtain ⟨a, e⟩ := V.ac_cls t u h u₁ u₂ _ (adm V pl (.of_forall w))
  rw [W.L.op_cls, reduction_class₂ V W pl w, reduction_class₂ V W pl w', e]
  exact Ga.le_off (fun s => (hs s).2) V.Λ (u₂.symm.trans o) (Ga.tame_iff.1 h).1 a (adm V pl (.of_forall w')) (.of_forall fun j m β c c0 k =>
    ⟨_, (FL _).off (σ j) (θ j) _ _ _ β _ _ (pl j) (Ga.r_pos j).le c0 (Ga.stable W _) (by rw [W.L.e_mp, FieldMatrixRepresentation.nf_m]) k⟩)
theorem rename_reduction_comm (g) (x : W.L.X ι) : V.renameLocal g ((rd V W pl ι).fil x) = (rd V W pl ι).fil (W.S.ren g x) := by
  refine Ga.fil_ext ((V.rv ι g).comp (rd V W pl ι)) ((rd V W pl ι).comp (um _ _ _)) (fun z => le_of_eq ?_) x
  obtain ⟨x, rfl, w⟩ := GB.rep_w W z
  change (V.rv ι g).f ((rd V W pl ι).f _) = (rd V W pl ι).f ((um _ _ _).f _)
  rw [ultraproductMap_class, reduction_class₂ V W pl w, V.renameMap_class ι g _ (adm V pl (.of_forall w)), reduction_class₂ V W pl fun j => by rw [W.L.e_rn]; exact Arith.word_act _ (w j)]
  simp only [W.L.e_rn]
  rfl
theorem complexPlace_reduction_copies_comm (ρ : RenamingFamily ν) (x : W.L.X ι) : (GB.cpY V ρ ι).fil ((rd V W pl ι).fil x) = (rd V W pl _).fil (W.L.cp ρ x) :=
  GB.fil_eq ((GB.cpY V ρ ι).comp (rd V W pl ι)) ((rd V W pl _).comp (um _ _ _)) (fun z => by
    obtain ⟨z, rfl, w⟩ := GB.rep_w W z
    have w' := fun j => GB.word_copy W (ρ j) (w j)
    change (GB.cpY V ρ ι).f ((rd V W pl ι).f _) ≤ (rd V W pl _).f ((um _ _ _).f _)
    rw [ultraproductMap_class, reduction_class₂ V W pl w, reduction_class₂ V W pl w']
    exact GB.copy_class_le_of_morphism V ρ (adm V pl (.of_forall w)) (adm V pl (.of_forall w')) fun j k => by beta_reduce; rw [GB.copies_apply_eq_pi]; exact GB.mor_red _ k _) x
end Y
section
variable {b : Base} {et r : ℕ → ℝ} (bd : Bud b et) (le : ∀ j, et j ≤ r j) (o : Lil b et r) {ι κ : ExponentialSizeIndexSets b}
abbrev sg : PeriodBoundConeSystems.Sight b (cF Y.Q4) :=
  { r := r, et := et, bud := bd, le := le, small := o, P := fun _ => Unit, σ := fun _ _ => Y.quad.2.choose, places := fun _ => Y.quad.2.choose_spec
    all := fun _ => Y.quad.1.symm }
theorem tame_iff_sight_tame {t : ComplexMatrixFamily κ ι} : Tame et t ↔ Sight.Tame (S := sg bd le o) fun j _ => t j := by simp only [Tame, Sight.Tame, forall_const]
theorem off_iff_sight_off {t t' : ComplexMatrixFamily κ ι} : Off et r t t' ↔ Sight.Off (S := sg bd le o) (fun j _ => t j) fun j _ => t' j := by simp only [Off, Sight.Off, forall_const]
end
theorem one_complex_place : SinglePlaceStatement := by
  intro A dg b K _ _ W m _ σ et r i bd le o
  obtain ⟨g, rfl⟩ := foundationStatement_holds A dg b _ (Y.smallF b Y.Q4)
  let S := sg bd le o
  have pl : ∀ j, Places fun _ : S.P j => σ := fun _ => Y.places i
  have T := fun {ι κ t} => (tame_iff_sight_tame bd le o (ι := ι) (κ := κ) (t := t)).1
  have a := g.a S
  have x := g.sx S
  have I := mapsIntoStatement_holds _ _ _ m.ms
  exact ⟨{
    Y := (g.V S).Y, red := (Y.rd (g.V S) W pl _).fil, act := fun t => (g.V S).act fun j _ => t j, ren := (g.V S).renameLocal
    cp := fun ρ => (GB.cpY (g.V S) ρ _).fil
    red_lip := fun ι => ⟨LengthPreservingMonotoneMap.lip _, fun y => ⟨(Fil.inner_le_mapVal _ (Y.rd (g.V S) W pl ι).hv (Y.rd (g.V S) W pl ι).ht y y).2, fun _ => LengthPreservingMonotoneMap.smul _ _ _⟩⟩
    red_iso := fun ι => (Y.exists_complexPlace_reduction (g.V S) W pl ι).choose_spec.2
    act_iso := fun t h => ⟨a.act_iso _ (T h), x.act_surj _ (T h)⟩
    act_one := x.act_one
    act_mul := fun _ _ h' h => ⟨(tame_iff_sight_tame bd le o).2 ((T h').mul (T h)), a.act_mul _ _ (T h') (T h)⟩
    act_off := fun _ _ h k => ⟨(tame_iff_sight_tame bd le o).2 ((T h).off ((off_iff_sight_off bd le o).1 k)), a.act_off _ _ (T h) ((off_iff_sight_off bd le o).1 k)⟩
    rename_iso := fun ι s s' => ⟨a.rename_iso ι s, fun y => (x.ren_mul s s' y).1, Y.rename_reduction_comm _ W pl s⟩
    rename_action_comm := fun s _ y h => x.rename_action_comm s _ y (T h)
    cp_iso := fun _ _ ρ => ⟨LengthPreservingMonotoneMap.iso (Ct.copy_inf₂ _ ρ), Y.complexPlace_reduction_copies_comm _ W pl ρ⟩
    cp_act := fun ρ _ y h => GB.copy_tame_action_comm _ ρ _ (T h) y
    alg := fun 𝒱 y y' s t n mn h k => by
      obtain ⟨θ, e⟩ := Wb.ev_choice (k.mono fun j k => TruncationEvaluationBound.near_mat (pl j) (Submodule.span _ {θ | (s j, θ) ∈ 𝒱 j}) (t := fun _ => t j) (fun _ => Submodule.span_mono
        (by rintro _ ⟨θ, m, e⟩; exact ⟨θ, Submodule.subset_span m, e⟩) k) (-r j))
      obtain ⟨q, z⟩ := Y.act_red (g.V S) W pl θ (T h) (ReductionNearSupport.off_of (e.mono fun _ e => e.2))
      rw [Y.rename_reduction_comm, z]
      exact congrArg _ (I.eq _ y y' s θ (I.mono _ 𝒱.sp _ _ n (.of_forall fun _ => le_rfl)) (e.mono fun _ e => e.1) q mn)
    low := fun θ H h l q k => (tame_iff_sight_tame bd le o).2 (Y.tame_low σ θ h l q k) }⟩

end TranscendenceDegreeOne.E
