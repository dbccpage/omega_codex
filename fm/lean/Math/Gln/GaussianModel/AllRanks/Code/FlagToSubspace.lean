import Gln.GaussianModel.AllRanks.Code.SubspaceChoice

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent Maass RamanujanBound RamanujanBound.Pigeon Lin.Sub Finset Filter

variable {L : Lin} [Tensor L] {c J A β : Type} [Fintype c] [Fintype A] [DecidableEq A] [Fintype β] {S₀ : Set Site}

theorem exists_bounded_flag_meanOn_near (z : GaussianFoundations.Flag (L.Sub β)) {B : ℝ} (p : 0 < B) : ∃ y : GaussianFoundations.Flag _, .const (-B) ≤ y ∧ y ≤ .const B ∧
    (∀ P, Flag.IsLat P → z.In P → y.In P) ∧ ∀ X, |y.meanOn X - z.meanOn X| ≤ ‖z‖ ^ 2 / B := by
  have s := (Flag.Score.max (-B)).comp (.min B)
  refine ⟨z.comp _ s, z.comp_const (.const _) ▸ z.comp_le_comp _ s (by simp), z.comp_const (.const _) ▸ z.comp_le_comp s _ (by simp [p.le]),
    fun P l h => h.comp l s, fun X => le_trans (b := dist (z.comp _ s) z) ?_ ?_⟩
  · have k (y z : GaussianFoundations.Flag (L.Sub β)) : y.meanOn X - z.meanOn X ≤ dist y z := ((y.integrates_meanOn X).sub (z.integrates_meanOn X)).le (y.integrates_dist z)
      fun t => by linarith [rk_le_rk_add_excess (y t ⊓ X) (z t ⊓ X), excess_inf_right_le (y t) (z t) X, excess_le_dist₂ (y t) (z t)]
    exact abs_sub_le_iff.2 ⟨k .., dist_comm z _ ▸ k ..⟩
  rw [Flag.dist_comp, Flag.norm_sq, ← MeasureTheory.integral_div]
  refine MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (z.integrable_sq.div_const B) (.of_forall fun x => (le_div_iff₀ p).2 ?_)
  obtain l | l := le_total |x| B
  · simp [show max (min x B) (-B) = x by grind, sq_nonneg]
  · rw [← sq_abs, sq]; gcongr ?_ * ?_; grind

variable [Products L]

theorem exists_packing (β : Type) [Finite β] [Nonempty β] (c0 : S₀.Countable) :
    ∃ (Φ : L.Sub (β ⊕ Unit)) (R : Set Site), IsPacking Φ ∧ R.Countable ∧ Disjoint S₀ R ∧ On R Φ := by
  obtain ⟨Φ, p, -⟩ := (Products.out (L := L)).packings β
  obtain ⟨g, o⟩ := exists_on_compl c0 Φ
  obtain ⟨R, l, cR, o⟩ := On.exists_countable o
  exact ⟨_, R, p.perm g, cR, Set.subset_compl_iff_disjoint_left.1 l, o⟩

theorem exists_packed [Nonempty β] (pt : β → A) {Z : L.Sub (c × β)} (sp : Splits Prod.fst Z) (c0 : S₀.Countable) :
    ∃ (R : Set Site) (Q : Partition L A) (Y : c → L.Sub Unit), R.Countable ∧ Disjoint S₀ R ∧ Q.In (On R) ∧ (∀ a, rk (Q a) = #{b | pt b = a} / Fintype.card β) ∧
      ∀ X : A → L.Sub c, (∀ a, On Rᶜ (X a)) → rk (RamanujanBound.diag Y ⊓ Q.mix X) = rk (Z ⊓ columns fun b => X (pt b)) / Fintype.card β := by
  classical
  obtain ⟨T, cT, oZ⟩ := exists_on Z
  obtain ⟨Φ, R, p, cR, d, o⟩ := exists_packing (L := L) β (c0.union cT)
  rw [Set.disjoint_union_left] at d
  have rank (a) : rk (pack Φ (axes {b | pt b = a})) = #{b | pt b = a} / Fintype.card β := by
    rw [p.rk_pack (On.indep (axes_mem ..) o d.1)]; simp [Set.ncard_eq_toFinset_card']
  let Q : Partition L A := ⟨fun a => pack Φ (axes {b | pt b = a}), top_unique (p.packs.unpack_le_iff.1 fun x m => by
    rw [← univ_sum_single x]; rw [p.packs.unpack_top] at m
    refine sum_mem fun b _ => unpack_mono (le_sup (mem_univ (pt b))) ?_
    rw [p.packs.unpack_pack]; exact ⟨mem_axes.2 (by grind), Lin.Sub.mem_pow.2 fun k => by by_cases e : k = b <;> simp [e, Lin.Sub.mem_pow.1 m b]⟩),
    by simp only [rank, ← sum_div]; rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]; simp⟩
  have oQ : Q.In (On R) := fun a => (On R).pack o (axes_mem ..)
  refine ⟨R, Q, fun v => pack Φ (Z.map (.pull (v, ·))), cR, d.1, oQ, rank, fun X x => ?_⟩
  have oX : On Rᶜ (columns fun b => X (pt b)) := (On _).reindex ((On _).pi fun _ => x _)
  have a : Q.mix X = pack (packAlong c Φ) (columns fun b => X (pt b)) := by
    refine eq_of_le_of_rk_le (Q.mix_le_iff'.2 fun a => (p.pack_tens (On.indep_compl o (x a)).symm _).ge.trans (pack_mono fun y m => mem_columns.2 fun b => ?_)) ?_
    · by_cases e : pt b = a; exacts [e ▸ (mem_tens.1 m).1 b, by simp [fun v => mem_axes.1 ((mem_tens.1 m).2 v) b e]]
    rw [p.rk_packAlong (On.indep_compl o oX).symm, Q.rk_mix fun a => oQ.off (x a), rk_columns, ← sum_fiberwise' univ pt fun a => rk (X a)]
    simp [Q, rank, sum_div, div_mul_eq_mul_div]
  have b : pack (packAlong c Φ) Z = RamanujanBound.diag fun v => pack Φ (Z.map (.pull (v, ·))) := (p.along c).pack_eq fun x y m => by
    simp only [RamanujanBound.mem_diag, fun v => p.packs.mem_pack_iff (X := Z.map (.pull (v, ·))) (mem_packAlong.1 m v), Lin.Sub.mem_map, Mat.pull_app, Classical.skolem]
    exact ⟨fun m => ⟨fun _ => x, fun _ => ⟨m, rfl⟩⟩, fun ⟨f, h⟩ => by convert sp.glue f (h · |>.1) with p; exact (congrFun (h p.1).2 p.2).symm⟩
  rw [a, ← b, ← (p.along c).pack_inf, p.rk_packAlong (On.indep_compl o ((On _).inf (On.compl oZ d.2.symm) oX)).symm, Nat.card_eq_fintype_card]

structure Packed (S₀ : Set Site) (P : A → J → L.Sub c) (C : ℝ) where
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint S₀ S
  Q : Partition L A
  lies : Q.In (On S)
  Y : c → L.Sub Unit
  w : Bool → A → ℝ
  ε : ℝ
  small : ε < C * ∑ a, |w true a - w false a|
  w_nonneg (s a) : 0 ≤ w s a
  w_le (s a) : w s a ≤ rk (Q a)
  sum : ∑ a, w true a = ∑ a, w false a
  upper (s) (X : A → L.Sub c) : (∀ a, On Sᶜ (X a)) → rk (RamanujanBound.diag Y ⊓ Q.mix X) ≤ ∑ a, w s a * rk (X a) + ε * Fintype.card c
  lower (s) (X : A → L.Sub c) : (X = ⊤ ∨ ∃ l, X = (P · l)) → ∑ a, w s a * rk (X a) ≤ rk (RamanujanBound.diag Y ⊓ Q.mix X) + ε * Fintype.card c

theorem SlotData.packed [Complete L] [Nonempty c] {P : A → J → L.Sub c} {C : ℝ} (h : SlotData S₀ P C) (c0 : S₀.Countable) (oP : ∀ a l, On S₀ (P a l)) :
    Nonempty (Packed S₀ P C) := by
  have c1 : (1 : ℝ) ≤ Fintype.card c := mod_cast Fintype.card_pos
  have : Nonempty h.β := not_isEmpty_iff.1 fun _ => by
    have a := h.upper true (fun _ => ⊥) (by simp)
    have b := h.small
    rw [show (columns fun _ : h.β => (⊥ : L.Sub c)) = ⊥ by ext; simp [funext_iff]] at a; simp at a b; nlinarith
  obtain ⟨B, B0, big, small⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all.2 fun s => eventually_all.2 fun b => eventually_ge_atTop |h.w s b|).and
    ((tendsto_id.const_div_atTop (‖h.z‖ ^ 2)).eventually_lt_const (sub_pos.2 h.small)))).exists
  obtain ⟨y, lo, hi, lat, near⟩ := exists_bounded_flag_meanOn_near h.z B0
  obtain ⟨V, cV, oy⟩ := Maass.exists_on_of_stronglyMeasurable y.antitone.stronglyMeasurable
  obtain ⟨T, Z, cT, dT, sp, mean, -⟩ := Pigeon.exists_stack (neg_lt_self B0) lo hi (c0.union cV) fun t => On.inr (oy t)
  obtain ⟨R, Q, Y, cR, dR, oQ, rank, meet⟩ := exists_packed h.pt (sp _ (lat _ (isLat_splits _) h.splits)) c0
  have pos : 0 < 2 * B * Fintype.card h.β := by positivity
  have total (s) (f : A → ℝ) : ∑ a, (∑ b with h.pt b = a, (h.w s b + B)) / (2 * B * Fintype.card h.β) * f a =
      (∑ b, h.w s b * f (h.pt b) + B * ∑ b, f (h.pt b)) / (2 * B * Fintype.card h.β) := by
    simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]; rw [mul_sum, ← sum_add_distrib, ← sum_fiberwise univ h.pt]
    congr! 3 with a _ b m; rw [(mem_filter.1 m).2, add_mul]
  have key (X : A → L.Sub c) (o : ∀ a, On (h.S ∪ T ∪ R)ᶜ (X a)) :
      rk (RamanujanBound.diag Y ⊓ Q.mix X) = (y.meanOn (columns fun b => X (h.pt b)) + B * ∑ b, rk (X (h.pt b))) / (2 * B * Fintype.card h.β) := by
    have := mean (columns fun b => X (h.pt b)) ((On _).reindex ((On _).pi fun _ => On.mono (o _) (by grind)))
    rw [rk_columns] at this; rw [meet X fun a => On.mono (o a) (by grind)]; field_simp; linarith
  have d := (h.disjoint.union_right (Set.disjoint_union_left.1 dT).1).union_right dR
  replace near X := abs_le.1 ((near X).trans (le_mul_of_one_le_right (by positivity) c1))
  refine ⟨_, (h.countable.union cT).union cR, d, Q, fun a => On.inr (oQ a), Y, fun s a => (∑ b with h.pt b = a, (h.w s b + B)) / (2 * B * Fintype.card h.β),
    (h.ε + ‖h.z‖ ^ 2 / B) / (2 * B * Fintype.card h.β), ?_, fun s a => div_nonneg (sum_nonneg fun b _ => by linarith [neg_le_of_abs_le (big s b)]) pos.le,
    fun s a => ?_, ?_, fun s X o => ?_, fun s X e => ?_⟩
  · simp only [← sub_div, ← sum_sub_distrib, add_sub_add_right_eq_sub, abs_div, abs_of_pos pos, ← sum_div, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (add_lt_of_lt_sub_left small) pos
  · grw [rank, le_of_abs_le (big s _), sum_const, nsmul_eq_mul]; field_simp; linarith
  · have a := total true 1; have b := total false 1
    have e := (h.mean true).trans (h.mean false).symm
    simp only [Pi.one_apply, mul_one] at a b; rw [← sum_mul, ← sum_mul] at e
    rw [a, b, mul_right_cancel₀ (by simp) e]
  · rw [key X o, total, div_mul_eq_mul_div, ← add_div]; gcongr ?_ / _
    linarith [h.upper s X fun a => On.mono (o a) (by grind), near (columns fun b => X (h.pt b))]
  · rw [key X (by obtain rfl | ⟨l, rfl⟩ := e; exacts [by simp, fun a => On.compl (oP a l) d.symm]), total, div_mul_eq_mul_div, ← add_div]; gcongr ?_ / _
    suffices ∑ b, h.w s b * rk (X (h.pt b)) ≤ h.z.meanOn (columns fun b => X (h.pt b)) + h.ε * Fintype.card c by linarith [near (columns fun b => X (h.pt b))]
    obtain rfl | ⟨l, rfl⟩ := e; swap; exact h.lower s l
    simpa [show (columns fun _ : h.β => (⊥ : L.Sub c)) = ⊥ from rk_eq_zero.1 (by simp [-rk_eq_zero]),
      show (columns fun _ : h.β => (⊤ : L.Sub c)) = ⊤ by ext; simp, h.mean] using h.upper true (fun _ => ⊥) (by simp)

end Grand.Code
