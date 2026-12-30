import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.LowFiltrations.HeightsReductions
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Part02
import Gln.AbcConjecture.Foundations.JetTheory.IndependenceClass

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Kt
open PP PeriodBoundConeSystems PeriodBoundConeSystems.Gw ValLat
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {I I' : Finset Name} {H R : ℝ}
theorem filtration_ext_of_step_eq {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {x y : IndexedFiltrationSpace W ι} (h : ∀ c, x.step c () = y.step c ()) : x = y := Fil.ext (funext fun c => funext fun _ => h c)
def reductionModuleMap (A : Arith) (ι : Type) [Fintype ι] [Nonempty ι] (q : Nat.Primes) : LengthPreservingMonotoneMap (Tm A.toLeveledPartitionPartyModel ι) (Tm (A.res q) ι) where
  f := ⟨fun x _ => A.red q (x ()), fun _ _ h _ => (A.red q).monotone (h ())⟩
  hv x := by rw [val_eq_inv_card_mul_length, val_eq_inv_card_mul_length]; exact congrArg _ (A.reduction_length _ _)
  ht := funext fun _ => eq_of_le_of_val_le le_top (by
    refine le_of_eq (Eq.trans ?_ (A.reduction_length q ⊤).symm)
    exact length_top_eq.trans (by rw [length_top_eq, A.mass, (A.res q).mass]))
theorem reduction_eq_filtration_map (q) : rd q = (reductionModuleMap A ι q).fil := funext fun x => by
  have e : ∃ y : IndexedFiltrationSpace (A.res q) ι, ∀ c, y.step c () = A.red q (x.step c ()) := ⟨(reductionModuleMap A ι q).fil x, fun _ => rfl⟩
  rw [rd, dif_pos e]; exact filtration_ext_of_step_eq e.choose_spec
def r1 (A : Arith) (q : Nat.Primes) : LengthPreservingMonotoneMap (A.M.Sub Unit) ((A.res q).M.Sub Unit) := ⟨A.red q, A.reduction_length q, A.red_top_unit q⟩
abbrev G1 (dg : Degree A) (I : Finset Name) (h : ℝ) (S : A.M.Sub Unit) : Prop := WOn I S ∧ -dg.deg S ≤ h
abbrev IsLowSubmoduleCondition (dg : Degree A) (I : Finset Name) (h : ℝ) (S : Tm A.toLeveledPartitionPartyModel ι) : Prop := WOn I (S ()) ∧ -dg.deg (S ()) ≤ h * card ι
theorem img {L L' : Type} [RkLat L] [RkLat L'] {G H} {x : Fil L} {y : Fil L'} (f : L → L') (e : ∀ c, y.step c = f (x.step c)) (t : f ⊤ = ⊤) (b : f ⊥ = ⊥)
    (h : IsLowFiltrationFor G H R x) : (Set.range y.step).encard ≤ ⌊R⌋₊ ∧ y.Within R :=
  ⟨(Set.encard_le_encard (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, (e a).symm⟩)).trans ((Set.encard_image_le f _).trans h.1),
    fun a k => by rw [e, h.2.1.low a k, t], fun a k => by rw [e, h.2.1.high a k, b]⟩
theorem lo_g {g : Ren} {y} (h : Lo dg I H R y) (w : ∀ c, WOn I' ((g • y).step c)) : Lo dg I' H R (g • y) :=
  have k := img (G := G1 dg I) (y := g • y) ((A.act.hom g).app Unit) (fun _ => rfl) (map_top _) (map_bot _) h
  ⟨k.1, k.2, fun c => ⟨w c, (congrArg _ (dg.act g _ (word (h.2.2 c).1))).trans_le (h.2.2 c).2⟩⟩
theorem wordOn_renaming {g : Ren} (r : Renaming g.1 I) {S : A.M.Sub Unit} (w : WOn I S) : WOn I ((A.act.hom g).app Unit S) :=
  (A.act.hom g).word (𝒰 := stepsOn LeveledPartitionParty.Plus A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
    .gen ⟨_, b, hx.move g.2, hI.move r.move_fine.1 r.move_fine.2, e ▸ A.act_F g x b hx⟩) w
theorem on {y : A.M.F} (h : ∀ c, WOn I (y.step c)) : LivesOn I y := livesOn_of_words fun t => FiniteLengthSystem.word_mem_cl (h t)
variable (T : TauLaws dg) (HL : HtLaws dg C)
include T HL
theorem gl1 : LowFiltrationHypotheses (G1 dg I) (r1 A) (84 * C) where
  mono l h := ⟨h.1, h.2.trans l⟩
  lat {h h' S S'} a b := by
    have m : mu (card Unit) ≤ 2 := by simpa [mu] using log_le (ι := Unit)
    have k := sub_lat T HL (word a.1) (word b.1) (h := h + h' + 84 * C) (by nlinarith [a.2, b.2, HL.one_le])
    exact ⟨⟨a.1.sup b.1, k.1⟩, ⟨a.1.inf b.1, k.2.1⟩, k.2.2⟩
theorem glX (l : Real.log (card ι) ≤ H) (H1 : 1 ≤ H) : LowFiltrationHypotheses (IsLowSubmoduleCondition (ι := ι) dg I) (reductionModuleMap A ι) (126 * C * H) where
  mono l h := ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))⟩
  lat {h h' S S'} a b := by
    have n : (0 : ℝ) < card ι := Nat.cast_pos.2 card_pos
    have m : C * mu (card ι) ≤ C * (card ι * (3 * H)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (log_le.trans (by linarith)) n.le) (zero_le_one.trans HL.one_le)
    have k := sub_lat T HL (word a.1) (word b.1) (h := (h + h' + 126 * C * H) * card ι) (by linarith [a.2, b.2])
    refine ⟨⟨a.1.sup b.1, k.1⟩, ⟨a.1.inf b.1, k.2.1⟩, fun s => ?_⟩
    simp only [val_eq_inv_card_mul_length, ← mul_sub, mul_left_comm _ (card ι : ℝ)⁻¹, ← Finset.mul_sum]
    exact (inv_mul_le_iff₀' n).2 (k.2.2 s)
theorem lo_gr (hT : BasicLawsStatement) [LinearOrder ι] {c : ℕ} (hc : 75 * C ≤ c) {x : IndexedFiltrationSpace _ ι} (R2 : 2 ≤ R) (l : Real.log (card ι) ^ 2 ≤ H) (H1 : 1 ≤ H) (h : IsLowFiltrationFor (IsLowSubmoduleCondition dg I) H R x) :
    (∃ h : ι → ℝ, ∑ s, h s ≤ R ^ (c + 8) * H * card ι ∧ ∀ s, 0 ≤ h s ∧ Lo dg I (h s) R (gr x s)) ∧
    HasTotalWeightAtMost (R ^ (c + 8) * H) fun q => dist (ds fun s => A.reduceFiltration q (gr x s)) (ds (gr (rd q x))) ^ 2 := by
  obtain ⟨f, f0, hf⟩ := sub_gr T HL l H1
  have n : (0 : ℝ) < card ι := Nat.cast_pos.2 card_pos
  have R0 : 0 ≤ R := by linarith
  have cd : (h.fin.toFinset.card : ℝ) ≤ R := (Nat.cast_le.2 h.card).trans (Nat.floor_le R0)
  have g : ∀ S ∈ h.fin.toFinset, WOn I (S ()) ∧ -dg.deg (S ()) + 75 * C * (H * card ι) ≤ R ^ c * (H * card ι) := fun S k => by
    obtain ⟨a, rfl⟩ := h.fin.mem_toFinset.1 k
    exact ⟨(h.2.2 a).1, by nlinarith [(h.2.2 a).2, mul_le_mul_of_nonneg_right ((add_le_add hc le_rfl).trans (pw R2)) (show 0 ≤ H * card ι by positivity)]⟩
  have wp : ∀ s S, WOn I S → WOn I (pcS (W := A.toLeveledPartitionPartyModel) s S) := fun (s : ι) _ w => Word.map _ (Word.inf w (Word.comap _ (Word.bot _)))
  have tp : ∀ {K} [Field K] (W : LeveledPartitionPartyModel K) (s : ι), pcS (W := W) s ⊤ = ⊤ ∧ pcS (W := W) s ⊥ = ⊥ := fun W s =>
    ⟨top_unique fun y _ => mem_pcS.2 ⟨Pi.single s (y ()), trivial, fun a l => Pi.single_eq_of_ne l.ne _, by simp⟩, by rw [pcS, bot_inf_eq]; exact Sub.map_bot _⟩
  have R5 : 32 ≤ R ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two R2 5)
  have fin : 32 * R ^ 2 * (R * (R ^ c * H)) ≤ R ^ (c + 8) * H := by
    rw [show 32 * R ^ 2 * (R * (R ^ c * H)) = 32 * (R ^ (c + 3) * H) by ring, show R ^ (c + 8) * H = R ^ 5 * (R ^ (c + 3) * H) by ring]
    gcongr
  refine ⟨⟨fun s => ∑ S ∈ h.fin.toFinset, -dg.deg (pcS (W := A.toLeveledPartitionPartyModel) s (S ())), ?_, fun s => ?_⟩, ?_⟩
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun S k => (hf _ (word (g S k).1)).1.trans (g S k).2).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ _ H]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ fin) n.le
    exact (mul_le_mul_of_nonneg_right cd (by positivity)).trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
  · have p := fun S k => neg_nonneg.2 (dg.nonpos _ (word (wp s _ (g S k).1)))
    have k := img (x := x) (y := gr x s) (fun S => pcS s (S ())) ((hT _ _).gr_step x s) (tp _ s).1 (tp _ s).2 h
    refine ⟨Finset.sum_nonneg p, k.1, k.2, fun a => ?_⟩
    rw [(hT _ _).gr_step]
    exact ⟨wp _ _ (h.2.2 a).1, Finset.single_le_sum p (h.fin.mem_toFinset.2 ⟨a, rfl⟩)⟩
  · refine Mk.mono (Mk.sum _ (fun S k => Mk.mono (hf _ (word (g S k).1)).2.1 (g S k).2 fun _ => le_rfl) (c := 32 * R ^ 2 / card ι) (by positivity))
      (le_trans ?_ fin) fun q => ?_
    · rw [show ∀ u, 32 * R ^ 2 / card ι * (u * (R ^ c * (H * card ι))) = 32 * R ^ 2 * (u * (R ^ c * H)) from fun u => by field_simp]
      gcongr
    have e₁ : ∀ a, (ds fun s => A.reduceFiltration q (gr x s)).step a = fun _ => HarderNarasimhan.directSumSub fun s => A.red q (pcS (W := A.toLeveledPartitionPartyModel) s (x.step a ())) :=
      fun a => funext fun _ => by simp only [(hT _ _).ds_step, Arith.reduceFil_step, (hT _ _).gr_step]
    have e₂ : ∀ a, (ds (gr (rd q x))).step a = fun _ => HarderNarasimhan.directSumSub fun s => pcS s (A.red q (x.step a ())) :=
      fun a => funext fun _ => by simp only [(hT _ _).ds_step, (hT _ _).gr_step, reduction_eq_filtration_map]; rfl
    have t : A.red q (⊤ : A.M.Sub ι) = ⊤ := congrFun (reductionModuleMap A ι q).ht ()
    have w₁ := (img (x := x) (y := ds fun s => A.reduceFiltration q (gr x s)) (fun S _ => HarderNarasimhan.directSumSub fun s => A.red q (pcS (W := A.toLeveledPartitionPartyModel) s (S ()))) e₁
      (funext fun _ => (congrArg _ (funext fun s => (congrArg _ (tp _ s).1).trans (A.red_top_unit q))).trans HarderNarasimhan.directSumSub_top)
      (funext fun _ => (congrArg _ (funext fun s => (congrArg _ (tp _ s).2).trans (Arith.red_bot q))).trans HarderNarasimhan.directSumSub_bot) h).2
    have w₂ := (img (x := x) (y := ds (gr (rd q x))) (fun S _ => HarderNarasimhan.directSumSub fun s => pcS s (A.red q (S ()))) e₂
      (funext fun _ => (congrArg _ (funext fun s => (congrArg _ t).trans (tp _ s).1)).trans HarderNarasimhan.directSumSub_top)
      (funext fun _ => (congrArg _ (funext fun s => (congrArg _ (Arith.red_bot q)).trans (tp _ s).2)).trans HarderNarasimhan.directSumSub_bot) h).2
    have s0 := Finset.sum_nonneg (s := h.fin.toFinset) fun S _ => f0 (S ()) q
    have d : ∀ a, d1 ((ds (gr (rd q x))).step a) ((ds fun s => A.reduceFiltration q (gr x s)).step a) ≤ (card ι : ℝ)⁻¹ * (2 * ∑ S ∈ h.fin.toFinset, f (S ()) q) := fun a => by
      rw [d1, val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, ← mul_sub, e₁, e₂]
      exact mul_le_mul_of_nonneg_left (((hf _ (word (h.2.2 a).1)).2.2 q).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun S _ => f0 (S ()) q) (h.fin.mem_toFinset.2 ⟨a, rfl⟩)) zero_le_two)) (by positivity)
    refine ((Real.le_sqrt dist_nonneg (by positivity)).1 (Fil.dist_le_of_near R0 w₁ w₂ (fun a => (rel_le_d1 _ _).trans ((d1_comm _ _).trans_le (d a)))
      fun a => (rel_le_d1 _ _).trans (d a))).trans_eq (by ring)
end Kt

open Kt PP ValLat in
theorem oneLevelLaws_conditional (hT : BasicLawsStatement) : OneLevelLawsStatement := by
  intro A dg
  obtain ⟨T, ⟨C, HL, -⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨c, hc⟩ := exists_nat_ge (200 * C)
  have C1 := HL.one_le
  have up : ∀ {R H : ℝ}, 2 ≤ R → 1 ≤ H → R ^ (c + 8) * H ≤ R ^ (7 * (c + 8) + 2) * H := fun a b =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith)
  have st : ∀ {K ι κ} [Field K] {W : LeveledPartitionPartyModel K} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {θ : Matrix κ ι K}, Bij θ →
      ∀ (x : IndexedFiltrationSpace W ι) a, (op θ x).step a () = (x.step a ()).map θ := fun h x a => let ⟨_, _, b, e⟩ := (hT _ _).exists_map_inducing_operator _ h; e ▸ b _
  have tb : ∀ I, G1 dg I 1 ⊤ ∧ G1 dg I 1 ⊥ := fun I => ⟨⟨Word.top _, by simp [dg.deg_top]⟩, Word.bot _, by simp [T.deg_bot]⟩
  refine ⟨7 * (c + 8) + 2, {
    reduction_eq_filtrationMap := fun q ι _ _ => ⟨reductionModuleMap A ι q, fun _ => rfl, reduction_eq_filtration_map q⟩
    reduction_directSum₂ := fun q _ _ _ z => filtration_ext_of_step_eq fun a => by
      rw [reduction_eq_filtration_map, (hT _ _).ds_step]
      exact (congrArg (A.red q) ((hT _ _).ds_step z a)).trans (Arith.red_tensorDirectSum ..)
    rd_op := fun q ι κ _ _ _ _ t h => ?_
    red_rn := reduction_smul
    lo_rn := fun I H R g y r h => lo_g h fun a => wordOn_renaming r (h.2.2 a).1
    low_exchange := fun I I₁ I₂ H R g y e d h => lo_g h fun a => PeriodBoundJetGap.Gap.Bn.jetGap_lemma3 e d (h.2.2 a).1
    lo_any := fun I H R g y h => let ⟨J, r⟩ := g.2
      ⟨I ∪ J, lo_g h fun a => wordOn_renaming (r.mono Finset.subset_union_right) (PeriodBoundJetGap.Gap.Bn.jetGap_lemma4 (h.2.2 a).1 Finset.subset_union_left)⟩
    lo_mono := fun I I' H H' R R' y a b d h => IsLowFiltrationFor.mono (G := G1 dg I') ⟨h.1, h.2.1, fun e => ⟨PeriodBoundJetGap.Gap.Bn.jetGap_lemma4 (h.2.2 e).1 a, (h.2.2 e).2.trans b⟩⟩ d
    lo_on := fun I H R y h => on fun a => (h.2.2 a).1
    lo_smul := fun I H R c y a b h => IsLowFiltrationFor.smul (G := G1 dg I) h (by linarith) b
    lo_norm := fun I H R r y a h => Kt.norm (G := G1 dg I) A.mass h.2.2 (IsLowFiltrationFor.top (G := G1 dg I) h) (IsLowFiltrationFor.bot (G := G1 dg I) h) a
    lo_F := fun I r Γ Z a h => ?_
    orth := fun I I' H R y y' d h h' => ?_
    lo_box := fun I H R y y' a b h h' =>
      have k := (gl1 T HL).box (c := c) (by nlinarith) (by linarith) a h h'
      ⟨(gl1 T HL).up (up a b) k.1, Mk.mono k.2.1 (up a b) fun _ => le_rfl, Mk.mono k.2.2 (up a b) fun _ => le_rfl⟩
    lo_sum := fun I H R N y a b d h => ((gl1 T HL).sum A.mass (fun q => (A.res q).mass) (c := c) (by linarith) le_rfl (tb I).1 (tb I).2 a b d h).imp
      fun x k => ⟨k.1.mono (pow_le_pow_right₀ (by linarith) (by omega)), k.2⟩
    low_directSum := fun I H R ι _ _ g y r h => ?_
    lo_op := fun I H R ι _ _ t x l a e b => ?_
    lowFamily_smul := fun I H R c _ _ _ x a b h => IsLowFiltrationFor.smul (G := IsLowSubmoduleCondition dg I) h (by linarith) b
    lowFamily_box := fun I H R ι _ _ x y a l b h h' => ?_
    lo_gr := fun I H R ι _ _ _ x a l b h =>
      have k := Kt.lo_gr T HL hT (c := c) (by linarith) a l b h
      ⟨k.1.imp fun _ u => ⟨u.1.trans (mul_le_mul_of_nonneg_right (up a b) (Nat.cast_nonneg _)), u.2⟩, Mk.mono k.2 (up a b) fun _ => le_rfl⟩ }⟩
  · have e : ι ≃ κ := equivOfCardEq (by simpa using (LinearEquiv.ofBijective (toLin' (intCastMatrix₂ (Kbar q) t)) h).finrank_eq)
    have h' : Bij (intCastMatrix₂ ℚ t) := (bij_iff e t).2 (Int.cast_ne_zero.2 fun z => (bij_iff e t).1 h (by rw [z, Int.cast_zero]))
    refine ⟨h', fun x => (Fil.ext (funext fun a => eq_of_le_of_val_le (fun _ => ?_) ?_)).symm⟩
    · rw [st h, reduction_eq_filtration_map, reduction_eq_filtration_map]
      exact (A.red_map q t _).1.trans_eq (congrArg _ (st h' x a).symm)
    · obtain ⟨_, -, -, u⟩ := (hT _ (A.res q)).exists_map_inducing_operator _ h
      obtain ⟨_, -, -, v⟩ := (hT _ A.toLeveledPartitionPartyModel).exists_map_inducing_operator _ h'
      simp only [u, v, reduction_eq_filtration_map, LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.hv, le_refl]
  · have l : Loc Z := ⟨I, h⟩
    have o : (LeveledPartitionParty.F (Setoid.ker Z)).IsOn I := LeveledPartitionParty.isOn_F fun _ _ e => h fun n k => congrFun e ⟨n, k⟩
    obtain ⟨y, -, -, d, k⟩ := Kt.norm (G := G1 dg I) (x := FZ A.toLeveledPartitionPartyModel Z) A.mass (fun b => ⟨.gen ⟨_, b, ⟨I, o⟩, o, rfl⟩,
      (neg_le.1 (T.deg_step _ ⟨_, b, ⟨I, o⟩, rfl⟩)).trans (by linarith [Real.log_two_lt_d9])⟩) (tb I).1 (tb I).2 a
    have r0 : (0 : ℝ) < r := lt_of_lt_of_le three_pos a
    have t : dist (FZ A.toLeveledPartitionPartyModel Z) ((FZ A.toLeveledPartitionPartyModel Z).clip r) ≤ 4 * JetTheory.H Z / r :=
      (abs_le_of_sq_le_sq' (((subGaussian_varFiltration l).dist_clip_sq_le_of_subGaussian le_rfl r0 one_le_two).trans_eq (by rw [norm_sq_varFiltration l]; push_cast; field_simp; ring))
        (by have := H_nonneg Z; positivity)).2
    refine ⟨_, k, Fil.mean_centered (mass_arith A) y, (dist_centered_le (mass_arith A) y (inInvariantPolarCone_variableFiltration l).mean).1.trans ((dist_triangle_right _ _ _).trans ((add_le_add d t).trans ?_))⟩
    rw [inv_eq_one_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ r0.le
    push_cast; nlinarith [H_nonneg Z, c.cast_nonneg (α := ℝ)]
  · have := inner_eq_zero_of_inN_of_livesOn d (inInvariantPolarCone_of_mean_eq_zero₂ (Fil.mean_centered (mass_arith A) y)) (on fun a => (h.2.2 _).1) (on fun a => (h'.2.2 a).1)
    rw [Fil.ctr, Fil.inner_addConst_left] at this
    linarith
  · have k := img (G := G1 dg I) (x := y) (y := ds fun a => g a • y) (fun S _ => HarderNarasimhan.directSumSub fun a => (A.act.hom (g a)).app Unit S)
      (fun a => funext fun _ => (hT _ _).ds_step _ a) (funext fun _ => (congrArg _ (funext fun a => ((A.act.hom (g a)).app Unit).map_top')).trans HarderNarasimhan.directSumSub_top)
      (funext fun _ => (congrArg _ (funext fun a => ((A.act.hom (g a)).app Unit).map_bot')).trans HarderNarasimhan.directSumSub_bot) h
    refine ⟨k.1, k.2, fun a => ?_⟩
    have u := fun s => (lo_g h fun a => wordOn_renaming (r s) (h.2.2 a).1).2.2 a
    rw [(hT _ _).ds_step, T.deg_dsum _ fun s => word (u s).1, ← Finset.sum_neg_distrib, mul_comm, ← nsmul_eq_mul]
    exact ⟨FiniteLengthSystem.word_sInf (Set.finite_range _) (Set.forall_mem_range.2 fun s => Word.comap _ (u s).1), Finset.sum_le_card_nsmul _ _ _ fun s _ => (u s).2⟩
  · have k := fun S w => deg_map (c := 3) (a := 1) T HL a (log_le.trans (by linarith)) zero_le_one t
      (Int.cast_ne_zero.1 ((bij_iff (.refl ι) t).1 b)) (by rw [one_mul]; exact e) 1 (S := S) w
    simp only [A.act.one] at k
    obtain ⟨s, hs⟩ := (k _ (Word.bot _)).1.exists_left_inv
    obtain ⟨s', hs'⟩ := (k _ (Word.bot _)).1.exists_right_inv
    have n : (0 : ℝ) ≤ H * card ι := by positivity
    have m : ∀ {u v : ℝ}, u ≤ v + (3 + 1 + 2 + 60 * C * 3) * (H * card ι) → v ≤ H * card ι → u ≤ (7 * (c + 8) + 2 : ℕ) * H * card ι := fun u v => by
      push_cast; nlinarith [mul_le_mul_of_nonneg_right hc n, mul_nonneg c.cast_nonneg n]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have i := img (G := IsLowSubmoduleCondition dg I) (x := x) (y := op (intCastMatrix₂ ℚ t) x) (fun S _ => (S ()).map (intCastMatrix₂ ℚ t)) (fun a => funext fun _ => st b x a)
        (funext fun _ => Sub.map_top hs') (funext fun _ => Sub.map_bot _) h
      exact ⟨i.1, i.2, fun a => by rw [st b]; exact ⟨(h.2.2 a).1.map _, m (k _ (word (h.2.2 a).1)).2.1 (h.2.2 a).2⟩⟩
    · have e : ∀ a, x.step a () = ((op (intCastMatrix₂ ℚ t) x).step a ()).map s := fun a => by rw [st b, Sub.map_map, hs, Sub.map_one]
      have i := img (G := IsLowSubmoduleCondition dg I) (x := op (intCastMatrix₂ ℚ t) x) (y := x) (fun S _ => (S ()).map s) (fun a => funext fun _ => e a)
        (funext fun _ => Sub.map_top hs) (funext fun _ => Sub.map_bot _) h
      refine ⟨i.1, i.2, fun a => ?_⟩
      have w : WOn I (x.step a ()) := e a ▸ (h.2.2 a).1.map s
      exact ⟨w, m (k _ (word w)).2.2 (st b x a ▸ (h.2.2 a).2)⟩
  · have g := glX (I := I) T HL l b
    have k := g.box (c := c) (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith) a h h'
    simp only [reduction_eq_filtration_map]
    exact ⟨g.up (up a b) k.1, Mk.mono k.2.1 (up a b) fun _ => le_rfl, Mk.mono k.2.2 (up a b) fun _ => le_rfl⟩

end JetModuleSystems.U
