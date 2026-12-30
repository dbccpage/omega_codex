import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.AsymptoticRankAgreement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι κ μ ν ν' : ExponentialSizeIndexSets b}

namespace Sight
variable {F : Fld} {S : Sight b F} {t t' t'' : S.Mat κ ι}
instance (j) : Nonempty (S.P j) := card_pos_iff.1 (by have := S.all j; have := Module.finrank_pos (R := ℚ) (M := F.L j); omega)
theorem et_ge (S : Sight b F) (j) : b.H₀ j ≤ S.et j ∧ 1 ≤ S.et j := by
  have := S.bud j; have := b.ge j; constructor <;> nlinarith
theorem log_le (S : Sight b F) (ι : ExponentialSizeIndexSets b) : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (ι.ι j)) ≤ C * S.et j := let ⟨C, h⟩ := ι.small
  ⟨|C|, h.mono fun j a => a.trans (mul_le_mul (le_abs_self C) (S.et_ge j).1 (by linarith [b.ge j]) (abs_nonneg C))⟩
def Rl (c : ℝ) (t : S.Mat κ ι) (s : S.Mat μ ι) : Prop := ∃ C : ℝ, ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ p,
  Rel (ε * card (ι.ι j)) (C * S.et j - c * S.r j) (t j p) (s j p)
theorem mul_le_max_mul_error_term (C C' : ℝ) (j) : C * S.et j ≤ max C C' * S.et j ∧ C' * S.et j ≤ max C C' * S.et j := by
  have := (S.et_ge j).2; constructor <;> gcongr; exacts [le_max_left _ _, le_max_right _ _]
theorem tame_iff : Tame t ↔ ι.Sim κ ∧ Rl (μ := ι) 0 t (fun _ _ => 1) ∧ Rl (κ := ι) 0 (fun _ _ => 1) t := by
  simp only [Tame, Rl, zero_mul, sub_zero]
  refine and_congr Iff.rfl ⟨fun ⟨C, h⟩ => ⟨⟨C, fun ε e => (h ε e).mono fun _ a p => (a p).1⟩, C, fun ε e => (h ε e).mono fun _ a p => (a p).2⟩,
    fun ⟨⟨C, h⟩, C', h'⟩ => ⟨max C C', fun ε e => ?_⟩⟩
  filter_upwards [h ε e, h' ε e] with j a a' p using ⟨(a p).mono le_rfl (mul_le_max_mul_error_term C C' j).1, (a' p).mono le_rfl (mul_le_max_mul_error_term C C' j).2⟩
theorem off_iff : Off t t' ↔ Rl (S := S) (μ := ι) 1 (fun j p => t j p - t' j p) fun _ _ => 1 := by simp only [Off, Rl, one_mul]
namespace Rl
variable {c c' : ℝ} {s s' : S.Mat μ ι}
theorem congr (h : Rl c t s) (e : ∀ j p, t' j p = t j p) (e' : ∀ j p, s' j p = s j p) : Rl c t' s' := by
  rwa [funext₂ e, funext₂ e']
theorem trans {u : S.Mat ν ι} (h : Rl c t s) (h' : Rl c' s u) : Rl (c + c') t u :=
  let ⟨C, h⟩ := h; let ⟨C', h'⟩ := h'; ⟨C + C', fun ε e => by
    filter_upwards [h _ (half_pos e), h' _ (half_pos e)] with j a a' p
    exact ((a p).trans (a' p)).mono (by linarith) (by linarith)⟩
theorem trans₀ {u : S.Mat ν ι} (h : Rl c t s) (h' : Rl 0 s u) : Rl c t u := by simpa using h.trans h'
theorem mul (h : Rl c t s) (m : ν.Sim ι) (u : S.Mat ι ν) : Rl (S := S) c (fun j p => t j p * u j p) fun j p => s j p * u j p :=
  let ⟨C, h⟩ := h; ⟨C, fun ε e => by
    filter_upwards [h _ (half_pos e), m.le] with j a l p using ((a p).mul _).mono (by nlinarith [l.1]) le_rfl⟩
theorem add (h : Rl c t s) (h' : Rl c t' s) : Rl (S := S) c (fun j p => t j p + t' j p) s :=
  let ⟨C, h⟩ := h; let ⟨C', h'⟩ := h'; ⟨max C C' + 1, fun ε e => by
    filter_upwards [h _ (half_pos e), h' _ (half_pos e)] with j a a' p
    exact (((a p).mono le_rfl (sub_le_sub_right (mul_le_max_mul_error_term C C' j).1 _)).add ((a' p).mono le_rfl (sub_le_sub_right (mul_le_max_mul_error_term C C' j).2 _))).mono
      (by linarith) (by linarith [(S.et_ge j).2])⟩
theorem neg (h : Rl c t s) : Rl (S := S) c (fun j p => -t j p) s := h.imp fun _ h ε e => (h ε e).mono fun _ a p => (a p).neg
theorem kron (h : Rl c t s) (ν : ExponentialSizeIndexSets b) : Rl (S := S) (ι := ι.mul ν) (κ := κ.mul ν) (μ := μ.mul ν) c (fun j p => t j p ⊗ₖ 1) (fun j p => s j p ⊗ₖ 1) ∧
    Rl (S := S) (ι := ν.mul ι) (κ := ν.mul κ) (μ := ν.mul μ) c (fun j p => 1 ⊗ₖ t j p) fun j p => 1 ⊗ₖ s j p :=
  ⟨h.imp fun _ h ε e => (h ε e).mono fun _ a p => (a p).kron_one.mono (by rw [card_prod]; push_cast; linarith) le_rfl,
    h.imp fun _ h ε e => (h ε e).mono fun _ a p => (a p).one_kron.mono (by rw [card_prod]; push_cast; linarith) le_rfl⟩
theorem near (h : Rl (S := S) 1 (fun j p => t j p - t' j p) t') : Rl 0 t t' ∧ Rl 0 t' t := by
  obtain ⟨C, h⟩ := h
  have k : ∀ᶠ j in (b.U : Filter ℕ), C * S.et j - 1 * S.r j ≤ -1 := by
    filter_upwards [S.small.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (|C| + 1) by positivity))] with j a
    have e := (S.et_ge j).2
    rw [div_lt_div_iff₀ (by linarith [S.le j]) (by positivity)] at a
    nlinarith [le_abs_self C]
  constructor <;> refine ⟨1, fun ε e => ?_⟩ <;> filter_upwards [h ε e, k] with j a k p
  exacts [((a p).near k).1.mono le_rfl (by linarith [(S.et_ge j).2]), ((a p).near k).2.mono le_rfl (by linarith [(S.et_ge j).2])]
end Rl
theorem Tame.tame_corank_le_eventually (h : Tame t) (ε : ℝ) (e : 0 < ε) : ∀ᶠ j in (b.U : Filter ℕ), ∀ p,
    (card (ι.ι j) : ℝ) - (t j p).rank ≤ ε * card (ι.ι j) ∧ (card (κ.ι j) : ℝ) - (t j p).rank ≤ ε * card (κ.ι j) := by
  obtain ⟨s, C, h⟩ := h
  filter_upwards [h (ε / 4) (by positivity), ExponentialSizeIndexSets.Lil.iff.1 s (ε / 4) (by positivity), ExponentialSizeIndexSets.Sim.le s] with j a l l' p
  have := (a p).2.rank_le; rw [rank_one] at this
  have := abs_le.1 l; have := mul_pos e (ι.pos j); have := mul_le_mul_of_nonneg_left l'.2 e.le
  constructor <;> linarith
theorem Rl.cancel {c} {s : S.Mat μ κ} {s' : S.Mat ν κ} (q : Tame t) (h : Rl (S := S) c (fun j p => s j p * t j p) fun j p => s' j p * t j p) :
    Rl c s s' := h.imp fun _ h ε e => by
  filter_upwards [h (ε / 4) (by positivity), q.tame_corank_le_eventually _ (half_pos e), ExponentialSizeIndexSets.Sim.le q.1] with j a l l' p
  exact (a p).cancel.mono (by linarith [(l p).2, mul_le_mul_of_nonneg_left l'.2 e.le]) le_rfl
theorem Tame.up (h : Tame t) : Rl (μ := ι) 0 t fun _ _ => 1 := (tame_iff.1 h).2.1
theorem Tame.lo (h : Tame t) : Rl (κ := ι) 0 (fun _ _ => 1) t := (tame_iff.1 h).2.2
theorem Tame.tame_mul_dominated_above {u : S.Mat μ κ} (h : Tame u) (s : ι.Sim κ) (t : S.Mat κ ι) : Rl (S := S) 0 (fun j p => u j p * t j p) t :=
  (h.up.mul s t).congr (fun _ _ => rfl) fun _ _ => (Matrix.one_mul _).symm
theorem Tame.tame_mul_dominated_below {u : S.Mat μ κ} (h : Tame u) (s : ι.Sim κ) (t : S.Mat κ ι) : Rl (S := S) 0 t fun j p => u j p * t j p :=
  (h.lo.mul s t).congr (fun _ _ => (Matrix.one_mul _).symm) fun _ _ => rfl
theorem Tame.kron_one (h : Tame t) (ν : ExponentialSizeIndexSets b) : Tame (S := S) (ι := ι.mul ν) (κ := κ.mul ν) (fun j p => t j p ⊗ₖ 1) ∧
    Tame (S := S) (ι := ν.mul ι) (κ := ν.mul κ) fun j p => 1 ⊗ₖ t j p :=
  ⟨tame_iff.2 ⟨ExponentialSizeIndexSets.Sim.mul h.1 (.refl _), (h.up.kron ν).1.congr (fun _ _ => rfl) fun _ _ => one_kronecker_one.symm,
    (h.lo.kron ν).1.congr (fun _ _ => one_kronecker_one.symm) fun _ _ => rfl⟩,
  tame_iff.2 ⟨ExponentialSizeIndexSets.Sim.mul (.refl _) h.1, (h.up.kron ν).2.congr (fun _ _ => rfl) fun _ _ => one_kronecker_one.symm,
    (h.lo.kron ν).2.congr (fun _ _ => one_kronecker_one.symm) fun _ _ => rfl⟩⟩
theorem Tame.one : Tame (S := S) (ι := ι) (κ := ι) fun _ _ => 1 := ⟨ExponentialSizeIndexSets.Sim.refl ι, 0, fun ε e => .of_forall fun j _ =>
  and_self_iff.2 ((Rel.refl _).mono (mul_pos e (ι.pos j)).le (by simp))⟩
theorem Tame.mul {u : S.Mat μ κ} (h' : Tame u) (h : Tame t) : Tame (S := S) fun j p => u j p * t j p := tame_iff.2 ⟨ExponentialSizeIndexSets.Sim.trans h.1 h'.1, (h'.tame_mul_dominated_above h.1 t).trans₀ h.up, h.lo.trans₀ (h'.tame_mul_dominated_below h.1 t)⟩
theorem Tame.of_mul_right {u : S.Mat μ κ} (h' : Tame (S := S) fun j p => u j p * t j p) (h : Tame t) : Tame u := tame_iff.2 ⟨(ExponentialSizeIndexSets.Sim.symm h.1).trans h'.1,
  .cancel h ((h'.up.trans₀ h.lo).congr (fun _ _ => rfl) fun _ _ => Matrix.one_mul _),
  .cancel h ((h.up.trans₀ h'.lo).congr (fun _ _ => Matrix.one_mul _) fun _ _ => rfl)⟩
theorem Tame.of_mul_left {u : S.Mat μ κ} (h' : Tame (S := S) fun j p => u j p * t j p) (h : Tame u) : Tame t := have s : ι.Sim κ := ExponentialSizeIndexSets.Sim.trans h'.1 (ExponentialSizeIndexSets.Sim.symm h.1)
  tame_iff.2 ⟨s, (h.tame_mul_dominated_below s t).trans₀ h'.up, h'.lo.trans₀ (h.tame_mul_dominated_above s t)⟩
theorem Tame.kron {c : S.Mat ν' ν} (h : Tame t) (h' : Tame c) :
    Tame (S := S) (ι := ι.mul ν) (κ := κ.mul ν') fun j p => t j p ⊗ₖ c j p := by
  simpa only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using (h.kron_one ν').1.mul (h'.kron_one ι).2
theorem Tame.off (h : Tame t) (o : Off t t') : Tame t' := have k := Rl.near (t := t') (t' := t) (((off_iff.1 o).neg.trans₀ h.lo).congr (fun _ _ => (neg_sub _ _).symm) fun _ _ => rfl)
  tame_iff.2 ⟨h.1, k.1.trans₀ h.up, h.lo.trans₀ k.2⟩
theorem Tame.mx {e : ∀ j, S.P j → ι.ι j → κ.ι j} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Function.Injective (e j p)) (s : ι.Sim κ) :
    Tame (S := S) (fun j p => mx ℂ (e j p)) ∧ Bd (S := S) fun j p => mx ℂ (e j p) := ⟨⟨s, 0, fun ε e => h.mono fun j a p => ⟨(upper_and_lower_bound_indexMatrix (a p)).1.mono (mul_pos e (ι.pos j)).le (by simp),
    (upper_and_lower_bound_indexMatrix (a p)).2.mono (mul_pos e (ι.pos j)).le (by simp)⟩⟩, 0, h.mono fun j a p => (upper_and_lower_bound_indexMatrix (a p)).1.mono le_rfl (by simp)⟩
theorem Tame.qi {θ : PeriodBoundConeSystems.Mat F.L κ ι} (h : Tame (S := S) fun j p => (θ j).map (S.σ j p)) : IsQuasiIsomorphism₂ θ := IsQuasiIsomorphism₂.iff.2 ⟨h.1, ExponentialSizeIndexSets.Lil.iff.2 fun ε e => (h.tame_corank_le_eventually ε e).mono fun j a => by
  have := (a (Classical.arbitrary _)).1
  rw [rk_map] at this; rwa [abs_of_nonneg (sub_nonneg.2 (rk_le θ j).1)]⟩
theorem Tame.int (t : PeriodBoundConeSystems.Mat (fun _ => ℤ) κ ι) (h : ℕ → ℝ) (q : IsQuasiIsomorphism₂ (k := fun _ => ℚ) fun j => intCastMatrix₂ ℚ (t j))
    (le : ∀ᶠ j in (b.U : Filter ℕ), b.H₀ j ≤ h j ∧ ∀ x y, |(t j x y : ℝ)| ≤ Real.exp (h j))
    (o : Tendsto (fun j => h j / S.et j) b.U (𝓝 0)) :
    Tame (S := S) (fun j _ => intCastMatrix₂ ℂ (t j)) ∧ Bd (S := S) fun j _ => intCastMatrix₂ ℂ (t j) := by
  obtain ⟨C, hC⟩ := ι.small; obtain ⟨C', hC'⟩ := κ.small
  have k : ∀ δ > 0, ∀ᶠ j in (b.U : Filter ℕ), h j + Real.log (card (ι.ι j)) + Real.log (card (κ.ι j)) ≤ δ * S.et j := fun δ e => by
    filter_upwards [hC, hC', le, o.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (1 + |C| + |C'|) by positivity))] with j a a' l o
    rw [div_lt_div_iff₀ (by linarith [(S.et_ge j).2]) (by positivity)] at o
    have := mul_le_mul (le_abs_self C) l.1 (by linarith [b.ge j]) (abs_nonneg C)
    have := mul_le_mul (le_abs_self C') l.1 (by linarith [b.ge j]) (abs_nonneg C')
    linarith
  have u : ∀ᶠ j in (b.U : Filter ℕ), Up 0 (1 * S.et j) (intCastMatrix₂ ℂ (t j)) := by
    filter_upwards [k 1 one_pos, le] with j a l
    exact (up_of_entries (h := h j) fun x y => by simpa [intCastMatrix₂] using l.2 x y).mono le_rfl a
  refine ⟨⟨q.sim, 1, fun ε e => ?_⟩, 1, u.mono fun _ a _ => a⟩
  filter_upwards [u, k _ (half_pos e), le, ExponentialSizeIndexSets.Lil.iff.1 (IsQuasiIsomorphism₂.iff.1 q).2 _ (half_pos e)] with j u a l r _
  have e0 : 0 < S.et j := by linarith [(S.et_ge j).2]
  refine ⟨u.mono (mul_pos e (ι.pos j)).le le_rfl, (lo_int (t j) (by linarith [b.ge j]) e0 l.2).mono ?_ (by simp)⟩
  have r' : ((t j).map (Int.cast : ℤ → ℂ)).rank = (intCastMatrix₂ ℚ (t j)).rank := by
    rw [← rk_map (Rat.castHom ℂ)]; congr 1
  have := (abs_le.1 r).2
  have := mul_le_mul_of_nonneg_left ((div_le_iff₀ e0).2 a) (ι.pos j).le
  rw [r', mul_div_assoc]; linarith
theorem Bd.kron {c : S.Mat ν' ν} (h : Bd t) (h' : Bd c) : Bd (S := S) (ι := ι.mul ν) (κ := κ.mul ν') fun j p => t j p ⊗ₖ c j p := let ⟨C, h⟩ := h; let ⟨C', h'⟩ := h'; ⟨C + C', by
  filter_upwards [h, h'] with j a a' p
  have x := ((a p).kron_one (ν := ν'.ι j)).mul ((1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ c j p)
  have y := (a' p).one_kron (ν := ι.ι j)
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at x
  rw [one_kronecker_one] at y
  exact (x.trans y).mono (by simp) (by linarith)⟩
theorem Bd.one : Bd (S := S) (ι := ι) (κ := ι) fun _ _ => 1 := ⟨0, .of_forall fun _ _ => (Rel.refl _).mono le_rfl (by simp)⟩
theorem Off.of_rank (h : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ p, ((t j p - t' j p).rank : ℝ) ≤ ε * card (ι.ι j)) : Off t t' := ⟨0, fun ε e => (h ε e).mono fun _ a p => (Rel.of_rank _ _ _).mono (a p) le_rfl⟩
theorem Off.of_eq (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, t j p = t' j p) : Off t t' := .of_rank fun ε e => h.mono fun j a p => by simpa [a p] using (mul_pos e (ι.pos j)).le
theorem Off.symm (h : Off t t') : Off t' t := off_iff.2 ((off_iff.1 h).neg.congr (fun _ _ => (neg_sub _ _).symm) fun _ _ => rfl)
theorem Off.trans (h : Off t t') (h' : Off t' t'') : Off t t'' := off_iff.2 (((off_iff.1 h).add (off_iff.1 h')).congr (fun _ _ => (sub_add_sub_cancel _ _ _).symm) fun _ _ => rfl)
theorem Off.mul_left {u : S.Mat μ κ} (h' : Tame u) (s : ι.Sim κ) (h : Off t t') :
    Off (S := S) (fun j p => u j p * t j p) fun j p => u j p * t' j p := off_iff.2 (by
  have := (h'.tame_mul_dominated_above s _).trans (off_iff.1 h); rw [zero_add] at this
  exact this.congr (fun _ _ => (Matrix.mul_sub _ _ _).symm) fun _ _ => rfl)
theorem Off.mul_right {u u' : S.Mat μ κ} (h' : Off u u') (h : Tame t) :
    Off (S := S) (fun j p => u j p * t j p) fun j p => u' j p * t j p := off_iff.2 (Rl.trans₀
  (((off_iff.1 h').mul h.1 t).congr (fun _ _ => (Matrix.sub_mul _ _ _).symm) fun _ _ => (Matrix.one_mul _).symm) h.up)
theorem Off.kron {c : S.Mat ν' ν} (h : Off t t') (s : ι.Sim κ) (h' : Tame c) :
    Off (S := S) (ι := ι.mul ν) (κ := κ.mul ν') (fun j p => t j p ⊗ₖ c j p) (fun j p => t' j p ⊗ₖ c j p) ∧
    Off (S := S) (ι := ν.mul ι) (κ := ν'.mul κ) (fun j p => c j p ⊗ₖ t j p) fun j p => c j p ⊗ₖ t' j p := by
  have k := (off_iff.1 h).kron ν'
  have a : Off (S := S) (ι := ι.mul ν') (κ := κ.mul ν') (fun j p => t j p ⊗ₖ 1) fun j p => t' j p ⊗ₖ 1 :=
    off_iff.2 (k.1.congr (fun _ _ => by ext; simp [sub_mul]) fun _ _ => one_kronecker_one.symm)
  have a' : Off (S := S) (ι := ν'.mul ι) (κ := ν'.mul κ) (fun j p => 1 ⊗ₖ t j p) fun j p => 1 ⊗ₖ t' j p :=
    off_iff.2 (k.2.congr (fun _ _ => by ext; simp [mul_sub]) fun _ _ => one_kronecker_one.symm)
  constructor
  · simpa only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using a.mul_right (h'.kron_one ι).2
  · simpa only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using a'.mul_right (h'.kron_one ι).1
theorem Tame.inv (h : Tame t) : ∃ u : S.Mat ι κ, Tame u ∧ Off (S := S) (fun _ _ => 1) (fun j p => u j p * t j p) ∧
    Off (S := S) (fun _ _ => 1) fun j p => t j p * u j p := by
  choose u a c using fun j p => exists_quasiInverse_rank_le (t j p)
  have o : Off (S := S) (fun _ _ => 1) fun j p => u j p * t j p := .of_rank fun ε e => (h.tame_corank_le_eventually ε e).mono fun j l p => by
    have := (Nat.cast_le (α := ℝ)).2 (a j p); rw [← rk_neg, neg_sub]; push_cast at this; linarith [(l p).1]
  refine ⟨u, (Tame.one.off o).of_mul_right h, o, .of_rank fun ε e => (h.tame_corank_le_eventually ε e).mono fun j l p => ?_⟩
  have := (Nat.cast_le (α := ℝ)).2 (c j p); rw [← rk_neg, neg_sub]; push_cast at this; linarith [(l p).2]
end Sight

end PeriodBoundConeSystems
