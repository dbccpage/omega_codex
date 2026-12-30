import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.Defs
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s a R β : ℝ} {B : Strip G} {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)}

theorem mass_over (S : Finset ℕ) (f : ℕ → ℝ) : (mass fun v : ℕ × G => if v.1 ∈ S then f v.1 else 0) = ∑ q ∈ S, f q := by
  rw [mass_eq_sum (A := S) fun _ h => ite_eq_right h]
  exact Finset.sum_congr rfl fun q h => by simp [h]

theorem isMarking_over {α : Type*} [Zero α] (Split : ℕ → Prop) (S : Finset ℕ) (f : ℕ → α) :
    IsMarking Split fun v : ℕ × G => if v.1 ∈ S then f v.1 else 0 := ⟨⟨S, fun _ h => ite_eq_right h⟩, fun _ _ _ _ => rfl⟩

theorem MarkedAt.clip {Good : ℕ → Prop} (h : MarkedAt K.Split Good S C) (k : 0 ≤ R) :
    MarkedAt K.Split Good S fun v => clip (C v) (-R) R :=
  h.map (FiniteCoverTheory.Flags.clip · (-R) R) (InCap.clip_eq_self_of_mem_Icc ⟨anchor_nonpos (neg_nonpos.2 k), anchor_nonneg k⟩)

theorem small_squash (h : MarkedAt K.Split Q.Good S C) (n : ∀ v, Neutral (C v)) (k : 0 ≤ R) (b : 0 ≤ β)
    (le : S.card * (β * (2 * R)) ≤ 1 / 4) : Q.Small S (squash S R β C) where
  toMarkedAt := ((h.clip k).map₂ (g := fun v => if v.1 ∈ S then -R else 0) ⟨h.good, fun _ h => ite_eq_right h, fun _ _ _ _ => rfl⟩
    GaussianFoundations.Flag.shift).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul β)
  neutral v := neutral_dil b (neutral_shift _ (neutral_clip_of_neutral (n v) _ _))
  range := ⟨_, by positivity, le, fun v => by
    suffices (GaussianFoundations.Flag.shift (clip (C v) (-R) R) (if v.1 ∈ S then -R else 0) ∈ Set.Icc (GaussianFoundations.Flag.const (-(2 * R))) (GaussianFoundations.Flag.const 0)) from
      ⟨by simpa [squash, dil_anchor b] using dil_mono β this.1, by simpa [squash] using dil_mono β this.2⟩
    split_ifs with m
    · exact (FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.shift (clip_mem_Icc_const (x := C v) (neg_le_self k)) (s := -R)) (by linarith) (by simp))
    · rw [(h.clip k).zero v m, GaussianFoundations.Flag.shift_zero]
      exact ⟨anchor_nonpos (by linarith), by simp⟩⟩

theorem translateAverage_squash {Good : ℕ → Prop} (h : MarkedAt K.Split Good S C) (k : 0 ≤ R) (b : 0 < β) (hs : 0 < s) (σ : G) :
    translateAverage (squash S R β C) s σ = ((β : ℝ) • GaussianFoundations.Flag.shift (translateAverage (fun v => clip (C v) (-R) R) (s * β) σ) (-(S.card * R))) := by
  unfold squash
  rw [translateAverage_dil _ hs b, translateAverage_shift (h.clip k).isMarking (isMarking_over _ S fun _ => -R) (mul_pos hs b), mass_over S fun _ => -R]
  simp

namespace Surface

variable (Q) in
theorem exists_frame : ∃ k ≥ (1 : ℝ), ∀ {S : Finset ℕ} {p : ℕ} {c : ℝ}, (∀ q ∈ S, Q.Good q) → Q.Good p → p ∉ S → 1 + log p + ∑ q ∈ S, log q ≤ c →
    ∃ p', Q.Frame S p p' (k * c) := by
  obtain ⟨N, big⟩ := Filter.eventually_atTop.1 Q.eventually_good
  have l := log_natCast_nonneg (2 * N.factorial)
  refine ⟨2 + log (2 * N.factorial : ℕ), by linarith, fun {S p c} good gp out le => ?_⟩
  have pos : 0 < p * ∏ q ∈ S, q := mul_pos (Q.prime gp).pos (Finset.prod_pos fun q m => (Q.prime (good q m)).pos)
  have pos' := mul_pos N.factorial_pos pos
  obtain ⟨p', pr, dvd⟩ := Nat.exists_prime_and_dvd (n := N.factorial * (p * ∏ q ∈ S, q) + 1) (by omega)
  have n : ¬p' ∣ N.factorial * (p * ∏ q ∈ S, q) := fun h => pr.not_dvd_one ((Nat.dvd_add_right h).1 dvd)
  refine ⟨p', good, gp, big _ (le_of_not_ge fun h => n ((Nat.dvd_factorial pr.pos h).mul_right _)) pr, out,
    fun m => n (((Finset.dvd_prod_of_mem _ m).mul_left _).mul_left _), fun e => n (e ▸ (dvd_mul_right ..).mul_left _), ?_⟩
  have a : log p' ≤ log (2 * N.factorial * (p * ∏ q ∈ S, q) : ℕ) :=
    log_le_log (mod_cast pr.pos) (Nat.cast_le.2 ((Nat.le_of_dvd (by omega) dvd).trans (by rw [mul_assoc 2]; omega)))
  rw [Nat.cast_mul, log_mul (by positivity) (mod_cast pos.ne'), Nat.cast_mul p, log_mul (mod_cast (Q.prime gp).ne_zero)
    (Nat.cast_ne_zero.2 (right_ne_zero_of_mul pos.ne')), Nat.cast_prod,
    log_prod fun q m => mod_cast (Q.prime (good q m)).ne_zero] at a
  nlinarith [log_natCast_nonneg p, Finset.sum_nonneg (s := S) fun q _ => log_natCast_nonneg q]

theorem exists_frame_of (good : ∀ q ∈ S, Q.Good q) (gp : Q.Good p) (out : p ∉ S) : ∃ p' c, Q.Frame S p p' c :=
  let ⟨_, _, h⟩ := Q.exists_frame
  (h good gp out le_rfl).imp fun _ h => ⟨_, h⟩

variable (Q) in
theorem exists_good (S : Finset ℕ) : ∃ p, Q.Good p ∧ p ∉ S :=
  ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually
    (Q.eventually_good.and (Nat.cofinite_eq_atTop ▸ S.eventually_cofinite_notMem))).exists.imp fun _ h => ⟨h.2.1 h.1, h.2.2⟩

theorem step_ord_of_nonpos (h : Q.Good p) (k : a ≤ 0) : (Q.ord p) a = ⊤ := step_eq_top (Q.inCap_ord h) k

theorem step_ord_of_one_le (h : Q.Good p) (k : 1 ≤ a) : (Q.ord p) a = ⊥ :=
  le_bot_iff.1 ((GaussianFoundations.Flag.antitone _ k).trans (GaussianFoundations.rk_eq_zero.1 (by rw [Q.len_ord h zero_le_one le_rfl, sub_self])).le)

theorem eht_horizontalVanishing (h : Q.Good p) (a : ℝ) : extendedHeight (Q.horizontalVanishing p a) = 0 := (ht_left _).trans (neutral_iff.1 (Q.neutral_ord h) a)

theorem antitone_horizontalVanishing : Antitone (Q.horizontalVanishing p) := fun _ _ h => Host.left.mono (GaussianFoundations.Flag.antitone _ h)

theorem horizontalVanishing_of_nonpos (h : Q.Good p) (k : a ≤ 0) : Q.horizontalVanishing p a = ⊤ := by rw [horizontalVanishing, step_ord_of_nonpos h k, Host.left.top]

theorem horizontalVanishing_of_one_le (h : Q.Good p) (k : 1 ≤ a) : Q.horizontalVanishing p a = ⊥ := by rw [horizontalVanishing, step_ord_of_one_le h k, Host.left.bot]

theorem len_ker_inf (h : Q.Good p) (ok : B.Ok) (k : 0 ≤ a) (le : a + B.mass ≤ 1) :
    GaussianFoundations.rk (Q.ker B ⊓ (Q.ord p) a) = 1 - a - B.mass := by
  simpa using Q.len_ker (s := {()}) (B := fun _ => B) h ⟨fun _ _ => ok, by simp⟩ k (by simpa using le)

namespace Thin
variable (h : Thin B)
include h

theorem mass_pos : 0 < B.mass := by have := h.pos; have := sub_pos.2 h.lt; unfold Strip.mass; positivity

theorem mass_le : B.mass ≤ B.h / 2 :=
  (div_le_self (mul_nonneg h.nonneg (sub_nonneg.2 h.le)) (Nat.one_le_cast.2 Fintype.card_pos)).trans
    (by nlinarith [h.short, h.pos])

theorem mass_le_quarter : B.mass ≤ 1 / 4 := by linarith [h.mass_le, h.le_half]

theorem log_nonneg : 0 ≤ log (2 / (B.hi - B.lo)) := Real.log_nonneg ((one_le_div (sub_pos.2 h.lt)).2 (by linarith [h.short]))

theorem slack_nonneg (k : 0 ≤ c) : 0 ≤ Q.slack c B := by
  have := h.pos; have := sub_pos.2 h.lt; have := h.log_nonneg; have := Q.cost_one_le_constant
  unfold slack; positivity

theorem len_ker : GaussianFoundations.rk (Q.ker B) = 1 - B.mass := by
  obtain ⟨p, g, -⟩ := Q.exists_good ∅
  simpa [step_ord_of_nonpos g] using len_ker_inf g h.toOk le_rfl (by linarith [h.mass_le_quarter])

theorem rk_stripVanishing : GaussianFoundations.rk (Q.stripVanishing B) = 1 - B.mass := (Host.left_embed.rk_eq _).trans h.len_ker

theorem ht_ker : extendedHeight (Q.ker B) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Q.ht_ker h.toOk h.lt (by linarith [h.le_half]))

theorem eht_stripVanishing_ne_top : extendedHeight (Q.stripVanishing B) ≠ ∞ := (ht_left _).trans_ne h.ht_ker

end Thin

theorem base_comm : Q.base S p p' = Q.base S p' p := by unfold base; simp only [or_comm]

namespace Frame
variable (h : Q.Frame S p p' c)
include h

theorem symm : Q.Frame S p' p c := ⟨h.good, h.snd, h.fst, h.snd_notMem, h.fst_notMem, h.ne.symm, by linarith [h.le]⟩

theorem one_le : 1 ≤ c := by
  linarith [h.le, log_natCast_nonneg p, log_natCast_nonneg p', Finset.sum_nonneg (s := S) fun q _ => log_natCast_nonneg q]

theorem marked : MarkedAt K.Split Q.Good (insert p (insert p' S)) (Q.base S p p') :=
  ⟨by simpa using ⟨h.fst, h.snd, h.good⟩, fun v m => by simp_all [base], fun q γ γ' n => by
    simp only [base, Q.curve_eq_ord_of_not_split (v := (q, _)) n]⟩

theorem base_fst (γ : G) : Q.base S p p' (p, γ) = Q.ord p := by simp [base, h.fst_notMem]

theorem base_snd (γ : G) : Q.base S p p' (p', γ) = Q.ord p' := by simp [base, h.snd_notMem]

theorem good_of {q : ℕ} (k : q = p ∨ q = p') : Q.Good q := k.elim (· ▸ h.fst) (· ▸ h.snd)

theorem neutral_base (v) : Neutral (Q.base S p p' v) := by
  unfold base; split_ifs with a b
  exacts [Q.neutral_curve (h.good _ a), Q.neutral_ord (h.good_of b), neutral_zero]

theorem inCap_base (v) : Q.base S p p' v ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const 1) := by
  unfold base; split_ifs with a b
  exacts [Q.inCap_curve (h.good _ a), Q.inCap_ord (h.good_of b), ⟨by simp, anchor_nonneg zero_le_one⟩]

theorem degree_strip_jets_le (t : Thin B) : dg (turn (Q.base S p p') (exp B.lo) B.σ) ⊤ - dg (turn (Q.base S p p') (exp B.lo) B.σ) (Q.ker B) ≤
    exp B.lo * (B.mass * (1 - B.mass + Q.slack c B)) := by
  have m := h.marked.isMarking.turn (exp B.lo) B.σ
  have := mass_le_mass ((m.map GaussianFoundations.Flag.mean).toSupp.map₂ (m.supp_J (GaussianFoundations.Flag.ind (Q.ker B))) fun _ a b => a - b)
    (isMarking_over K.Split (insert p (insert p' S)) fun q => exp B.lo * B.mass * B.h * log q).toSupp fun v => by
      have one : B.h ≤ 1 := by linarith [t.le_half]
      simp only [turn, base, GaussianFoundations.Flag.mean_smul _ (exp_nonneg _), Finset.mem_insert, ← or_assoc]
      by_cases a : v.1 ∈ S
      · have := Q.J_curve (v := (v.1, v.2 * B.σ⁻¹)) (h.good _ a) t.toOk t.lt one
        simp only [a, or_true, ite_true, inv_mul_cancel_right] at this ⊢
        linarith
      by_cases b : v.1 = p ∨ v.1 = p'
      · simp only [a, b, true_or, ite_true, ite_false]
        linarith [Q.J_ord v.2 (h.good_of b) t.toOk t.lt one]
      · simp [a, b]
  rw [mass_sub (m.map GaussianFoundations.Flag.mean).toSupp (m.supp_J _), mass_over _ fun q => exp B.lo * B.mass * B.h * log q, ← Finset.mul_sum,
    Finset.sum_insert (by simp [h.ne, h.fst_notMem]), Finset.sum_insert h.snd_notMem] at this
  have pos := mul_pos (exp_pos B.lo) t.mass_pos
  have e := ENNReal.toReal_le_of_le_ofReal (by
    have := t.pos; have := sub_pos.2 t.lt; have := t.log_nonneg; have := Q.cost_one_le_constant; have := t.mass_pos; positivity)
    (Q.ht_ker t.toOk t.lt (by linarith [t.le_half]))
  rw [degree_top_eq_mass_mean, dg_eq_loc_sub_eht, loc, slack]
  nlinarith [mul_le_mul_of_nonneg_left h.le (mul_pos pos t.pos).le, mul_le_mul_of_nonneg_left t.mass_le pos.le, mul_pos pos t.pos]

theorem above_base (t : Thin B) : above (Q.ker B) (translateAverage (Q.base S p p') (exp B.lo) B.σ) ≤ B.mass * (1 - B.mass + Q.slack c B) := by
  refine le_of_mul_le_mul_left (le_trans ?_ (h.degree_strip_jets_le t)) (exp_pos _)
  rw [← above_dil _ _ (exp_nonneg _), dil_translateAverage _ (exp_pos _)]
  exact above_average_le_degree_sub (h.marked.isMarking.turn _ _) t.ht_ker

theorem ord_le (hs : 0 < s) (σ : G) : Q.ord p ≤ translateAverage (Q.base S p p') s σ := by
  have m := isMarking_over (G := G) K.Split {p} fun _ => s
  have := averageMono (m.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · (Q.ord p))) (h.marked.isMarking.turn s σ) fun v => by
    simp only [Finset.mem_singleton, turn]
    split_ifs with e
    · rw [e, h.base_fst]
    · simpa using dil_mono s (h.inCap_base _).1
  rw [av_smul_of_neutral m (fun _ => by positivity) (Q.neutral_ord h.fst), mass_over _ fun _ => s, Finset.sum_singleton] at this
  simpa only [inv_dil_dil hs, translateAverage] using dil_mono s⁻¹ this

theorem right_le (t : Thin B) (hs : 0 < s) (σ : G) (y : GaussianFoundations.Flag (W.Sub Unit)) (a : ℝ) : right (y a) ≤
    Q.stripVanishing B ⊔ (GaussianFoundations.Flag.map (translateAverage (Q.base S p p') s σ) left + GaussianFoundations.Flag.map y right) (1 - B.mass + a) := by
  have pr := Host.isProd (W := W)
  have m0 : 0 ≤ 1 - B.mass := by linarith [t.mass_le_quarter]
  have e : Q.stripVanishing B ⊔ Q.horizontalVanishing p (1 - B.mass) ⊓ right (y a) = Q.stripVanishing B ⊔ right (y a) := by
    refine GaussianFoundations.eq_of_le_of_rk_le (sup_le_sup_left inf_le_right _) ?_
    have x := len_modular (Q.stripVanishing B) (right (y a))
    have z := len_modular (Q.stripVanishing B) (Q.horizontalVanishing p (1 - B.mass) ⊓ right (y a))
    rw [← inf_assoc, ← pr.left.embed.inf, (indep pr).len_inf, (indep pr).len_inf, len_ker_inf h.fst t.toOk m0 (by simp),
      Q.len_ord h.fst m0 (by linarith [t.mass_pos])] at z
    rw [(indep pr).len_inf, pr.right.embed.rk_eq, t.len_ker] at x
    linarith
  refine le_sup_right.trans (e.ge.trans (sup_le_sup_left (le_trans ?_ (inf_apply_le_add_apply ..)) _))
  rw [map_apply_of_isSpec pr.left.embed.toIsSpec, map_apply_of_isSpec pr.right.embed.toIsSpec]
  exact inf_le_inf_right _ (GaussianFoundations.Flag.Map.mono _ (GaussianFoundations.Flag.le_def.1 (h.ord_le hs σ) _))

end Frame

namespace Small
variable (h : Q.Small S C)
include h

theorem inCap_translateAverage (hs : 0 < s) (σ : G) : translateAverage C s σ ∈ Set.Icc (GaussianFoundations.Flag.const (-(1 / 4))) (GaussianFoundations.Flag.const 0) := by
  obtain ⟨b, -, le, k⟩ := h.range
  refine FiniteCoverTheory.Flags.InCap.mono (Av.inCap_translateAverage h.isMarking (isMarking_over _ S fun _ => -b) .zero (fun v => ?_) hs σ) ?_ (by simp)
  · split_ifs with m
    · exact k v
    · simp [h.zero v m, Set.mem_Icc]
  · simpa [mass_over S fun _ => -b] using le

theorem av_mem_Icc_neg_quarter_zero : av C ∈ Set.Icc (GaussianFoundations.Flag.const (-(1 / 4))) (GaussianFoundations.Flag.const 0) := translateAverage_one C ▸ h.inCap_translateAverage one_pos 1

theorem inCap_lam (B : Strip G) : lam C B ∈ Set.Icc (GaussianFoundations.Flag.const (3 / 4)) (GaussianFoundations.Flag.const 1) := FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.shift (h.inCap_translateAverage (exp_pos _) _) (s := 1)) (by norm_num) (by simp)

theorem rho_eq_one {t : ℝ} (k : t ≤ 3 / 4) : rho C t = 1 := by rw [rho, step_eq_top h.av_mem_Icc_neg_quarter_zero (by linarith)]; exact total_eq

theorem rho_eq_zero {t : ℝ} (k : 1 < t) : rho C t = 0 := by rw [rho, step_eq_bot h.av_mem_Icc_neg_quarter_zero (by linarith)]; simp

end Small

end Surface
end FiniteCoverTheory.DivisibilityMarkings.Av
