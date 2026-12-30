import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.ScalingFrobenius
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Surface
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees Filter Topology MeasureTheory Sec
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s t a a' b : ℝ} {B : Strip G} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}
  {δ m r : ℝ} {Z : W.Sub Unit}

variable (Q) in
structure Far (c δ : ℝ) (B : Strip G) : Prop extends Thin B where
  length : B.hi - B.lo ≤ δ
  thick : B.h ≤ δ
  slack_le : Q.slack c B ≤ δ
  high : δ⁻¹ ≤ B.lo
  low : B.h * B.lo ≤ δ
  heavy : δ⁻¹ ≤ B.mass ^ 2 * exp B.lo

theorem Far.div_le (f : Q.Far c δ B) {H : ℝ} (h : 0 ≤ H) : H / exp B.lo ≤ H * δ * B.mass ^ 2 := by
  have := (inv_le_iff_one_le_mul₀ (f.pos.trans_le f.thick)).1 f.heavy
  rw [div_le_iff₀ (exp_pos _)]
  nlinarith

variable (Q) in
theorem exists_far (c : ℝ) {P : ℝ} (pos : 0 < P) (d : 0 < δ) : ∃ N > 0, ∀ᶠ h in 𝓝[>] 0, ∃ ξ,
    (∀ i : ℕ × G, Thin (per ξ P N h i)) ∧ ∀ i ∈ Finset.range N ×ˢ .univ, Q.Far c δ (per ξ P N h i) := by
  obtain ⟨N, n, short, ev⟩ := ((eventually_gt_atTop 0).and (Q.eventually_per c pos d)).exists
  have t := tendsto_inv_nhdsGT_zero.const_mul_atTop d
  refine ⟨N, n, ?_⟩
  filter_upwards [ev, self_mem_nhdsWithin, t.eventually_ge_atTop (δ⁻¹ + P), (((tendsto_exp_div_pow_atTop 2).comp t).atTop_mul_const
    (r := (δ * (P / N) / Fintype.card G) ^ 2 / exp P) (by positivity)).eventually_ge_atTop δ⁻¹] with h ⟨le, k⟩ (h0 : 0 < h) x y
  have th (i) := (k (δ * h⁻¹ - P) i).1
  refine ⟨_, th, fun i m => ?_⟩
  obtain ⟨a, b⟩ := per_mem th m
  refine ⟨th i, by simpa using short, le, (k _ i).2, by linarith, ?_, y.trans ?_⟩
  · rw [per_h, mul_comm, ← le_mul_inv_iff₀ h0]; linarith [(th i).lt]
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (exp_le_exp.2 a) (sq_nonneg _))
    simp only [Function.comp, per_mass, exp_sub]
    field_simp

variable (Q) in
structure Bounded (c : ℝ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (t : ℝ) (Y : W.Sub Unit) : Prop where
  ht : extendedHeight Y ≠ ∞
  near : ∀ s < t, ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ B, Q.Far c δ B → GaussianFoundations.exc Y (Q.stripVanishing B ⊔ right ((lam C B) s)) ≤ B.mass * ε

theorem Bounded.bot : Q.Bounded c C t ⊥ :=
  ⟨by simp, fun _ _ _ e => .of_forall fun _ _ f => (FiniteCoverTheory.Flags.exc_eq_zero_of_le bot_le).trans_le (mul_pos f.mass_pos e).le⟩

theorem Bounded.sup (h : Q.Bounded c C t X) (k : Q.Bounded c C t Y) : Q.Bounded c C t (X ⊔ Y) :=
  ⟨ht_sup_ne h.ht k.ht, fun s lt ε e => ((h.near s lt _ (half_pos e)).and (k.near s lt _ (half_pos e))).mono fun _ h B f =>
    (GaussianFoundations.excess_sup_le₂ ..).trans (by linarith [h.1 B f, h.2 B f])⟩

theorem Bounded.mono (h : Q.Bounded c C t X) (le : s ≤ t) : Q.Bounded c C s X := ⟨h.ht, fun u lt => h.near u (lt.trans_le le)⟩

variable (Q) in
def Sparse (p : ℕ) (r : ℝ) (Y : W.Sub Unit) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p a) - GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p b) ≤ (b - a) * r

theorem eventually_mul_le (H : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, H * δ ≤ ε :=
  ((continuous_const_mul H).tendsto' 0 0 (mul_zero H)).eventually_le_const e

private theorem layer_le (g : Q.Good p) (k : Q.Small S C) (fin : extendedHeight Y ≠ ∞) {N : ℕ} {ξ h ε : ℝ} (e : 0 < ε)
    (th : ∀ i : ℕ × G, Thin (per ξ (log p) N h i)) (near : ∀ i ∈ Finset.range N ×ˢ .univ,
      GaussianFoundations.exc Y (Q.stripVanishing (per ξ (log p) N h i) ⊔ right ((lam C (per ξ (log p) N h i)) s)) ≤ (per ξ (log p) N h i).mass * ε)
    (low : (extendedHeight Y).toReal / exp ξ ≤ (ε / 2 * (h * log p)) ^ 2) (a0 : 0 ≤ a) (eq : b = a + (1 + ε) * (h * log p)) (b1 : b ≤ 1) :
    GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p a) - GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p b) ≤ (b - a) * (rho C s + 3 * ε) := by
  have pos : 0 < h * log p := mul_pos (th (0, 1)).pos (log_pos g)
  have pos' := mul_pos e pos
  have d := mul_pos (half_pos pos') (exp_pos ξ)
  have le : a ≤ b := by linarith
  have hl : extendedHeight (Y ⊓ Q.horizontalVanishing p a) ≤ extendedHeight Y := (ht_inf_le ..).trans_eq (by rw [eht_horizontalVanishing g, add_zero])
  obtain ⟨ω, x, vanish, onto⟩ := ((exists_typical 𝒟 ⟨p, Q.prime g⟩ d (ne_top_of_le_ne_top fin hl) (eht_horizontalVanishing g b)).and_eventually <|
    ((Finset.range N ×ˢ .univ).eventually_all.2 fun i m => Q.vanish_deep (p := ⟨p, Q.prime g⟩) g (th i).toOk a0 le b1 d
      (mul_lt_mul (by simp only [per_h]; linarith) (exp_le_exp.2 (per_mem th m).1) (exp_pos _) (by simp only [per_h]; linarith))).and
    (Q.onto_deep (p := ⟨p, Q.prime g⟩) g (per_family th (Finset.range N ×ˢ .univ)) a0 (le.trans b1) d fun i m =>
      ⟨(per_mem th m).1, (per_mem th m).2, by simp only [per_h]; linarith⟩)).exists
  have fl : Q.Fills _ _ _ _ _ := ⟨GaussianFoundations.Flag.antitone _ le, fun i _ => th i, vanish, onto⟩
  have y := (fl.gap_le (inf_le_right (a := Y)) fun i => Reduced.red _ ((lam C (per ξ (log p) N h i)) s)).trans
    (add_le_add le_rfl (Finset.sum_le_sum (g := fun i => (per ξ (log p) N h i).mass * (ε + rho C s)) fun i m => by
      rw [len_grade (grade_red _), k.len_step, mul_add]
      exact add_le_add ((excess_red_cylinder_le (th i) (fl.gap_ker i m) inf_le_right _).trans
        ((FiniteCoverTheory.Flags.excess_mono_left inf_le_left _).trans (near i m))) le_rfl))
  rw [← Finset.sum_mul, sum_per_univ th, gap_ord_ord g a0 le b1] at y
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_assoc, inf_eq_right.2 (antitone_horizontalVanishing le)] at x
  have : (extendedHeight (Y ⊓ Q.horizontalVanishing p a)).toReal / (ε * (h * log p) / 2 * exp ξ) ≤ ε * (h * log p) := by
    rw [div_le_iff₀ (by positivity)] at low ⊢
    linarith [ENNReal.toReal_mono fin hl, mul_pos pos' d]
  have r : 0 ≤ rho C s := GaussianFoundations.rk_nonneg _
  refine (x.trans (add_le_add y this)).trans ?_
  rw [eq]
  linarith [mul_nonneg pos'.le r, mul_pos pos' e]

theorem Bounded.sparse (h : Q.Bounded c C t Y) (g : Q.Good p) (k : Q.Small S C) : Q.Sparse p (rho C t) Y := by
  intro a b a0 le
  have r (t) : 0 ≤ rho C t := GaussianFoundations.rk_nonneg _
  wlog b1 : b ≤ 1 generalizing b
  · rw [horizontalVanishing_of_one_le g (le_of_not_ge b1)]
    obtain a1 | a1 := le_total a 1
    · exact (horizontalVanishing_of_one_le g le_rfl ▸ this 1 a1 le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith) (r t))
    · rw [horizontalVanishing_of_one_le g a1, sub_self]; exact mul_nonneg (sub_nonneg.2 le) (r t)
  obtain rfl | lt := le.eq_or_lt
  · simp
  have ab := sub_pos.2 lt
  have P := log_pos g
  rw [← div_le_iff₀' ab]
  refine ge_of_tendsto (tendsto_step (av C) (t - 1)).toLen (eventually_nhdsWithin_of_forall fun s (st : s < _) => ?_)
  suffices ∀ ε > 0, _ ≤ rho C (s + 1) + 3 * ε from le_of_forall_pos_le_add fun ε e =>
    (this (ε / 3) (by positivity)).trans_eq (by rw [rho, add_sub_cancel_right]; ring)
  intro ε e
  obtain ⟨δ, d, near, low⟩ := ((h.near (s + 1) (by linarith) ε e).and
    (eventually_mul_le (extendedHeight Y).toReal (pow_pos (half_pos e) 2))).exists_gt
  obtain ⟨N, n, ev⟩ := Q.exists_far c P d
  obtain ⟨M, m, ξ, th, far⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (r := (1 + ε) * log p / (b - a)) (by positivity))).eventually ev)).exists
  have α : (1 + ε) * (((fun x : ℝ => x⁻¹) ∘ fun x : ℕ => x * ((1 + ε) * log p / (b - a))) M * log p) = (b - a) / M := by
    simp only [Function.comp]; field_simp
  generalize ((fun x : ℝ => x⁻¹) ∘ _) M = h' at th far α
  have z : ((0, 1) : ℕ × G) ∈ Finset.range N ×ˢ .univ := by simpa
  have mM : M * ((b - a) / M) = b - a := mul_div_cancel₀ _ (by positivity)
  have := Finset.sum_le_sum (s := .range M) fun j mj => layer_le (a := a + j * ((b - a) / M)) (b := a + (j + 1 : ℕ) * ((b - a) / M))
    g k h.ht e th (fun i m => near _ (far i m)) (by
      rw [mul_pow, ← sum_per_univ th]
      refine le_trans (by simp) (((far _ z).div_le (extendedHeight Y).toReal_nonneg).trans ?_)
      exact mul_le_mul low (pow_le_pow_left₀ (th _).mass_pos.le (Finset.single_le_sum (fun i _ => (th i).mass_pos.le) z) 2)
        (sq_nonneg _) (sq_nonneg _)) (by positivity) (by rw [α]; push_cast; ring)
    (by
      have : ((j + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.2 (Finset.mem_range.1 mj)
      linarith [mul_le_mul_of_nonneg_right this (div_nonneg ab.le M.cast_nonneg)])
  rw [Finset.sum_range_sub' fun j : ℕ => GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p (a + j * ((b - a) / M))), ← Finset.sum_mul,
    Finset.sum_range_sub fun j : ℕ => a + j * ((b - a) / M), mM] at this
  rw [div_le_iff₀' ab]
  simpa using this

variable (Q) in
structure IsCurve (Z : W.Sub Unit) (m : ℝ) : Prop where
  ht : extendedHeight Z ≠ ∞
  le : m ≤ 1 / 4
  len_eq : GaussianFoundations.rk Z = 1 - m
  lies (S : Finset ℕ) : ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ c B, Q.Far c δ B → Lies 𝒟 S Z (Q.ker B) ((m - ε) * exp B.lo)

theorem IsCurve.nonneg (h : Q.IsCurve Z m) : 0 ≤ m := by linarith [h.len_eq, len_le_one Z]

theorem isCurve_top : Q.IsCurve ⊤ 0 := ⟨by simp, by norm_num, by simp, fun _ ε e => .of_forall fun _ _ B _ =>
  ⟨∅, 0, fun _ => ∅, by simpa using (mul_pos e (exp_pos B.lo)).le, by simp⟩⟩

theorem Thin.isCurve (t : Thin B) : Q.IsCurve (Q.ker B) B.mass := ⟨t.ht_ker, t.mass_le_quarter, t.len_ker, fun S _ e =>
  let ⟨_, d, h⟩ := Q.far S t.toOk (by linarith [t.le_half]) e
  (eventually_le_nhds d).mono fun _ le _ B f => h B f.toOk (f.length.trans le) (f.thick.trans le)
    ((inv_anti₀ (f.pos.trans_le f.thick) le).trans f.high) (f.low.trans le)⟩

variable (Q) in
def zeros (p p' : ℕ) (Z : W.Sub Unit) (a a' : ℝ) : W.Sub Unit := left Z ⊓ Q.horizontalVanishing p' a' ⊓ Q.horizontalVanishing p a

theorem zeros_comm : Q.zeros p p' Z a a' = Q.zeros p' p Z a' a := inf_right_comm ..

theorem zeros_anti {b' : ℝ} (h : a ≤ b) (k : a' ≤ b') : Q.zeros p p' Z b b' ≤ Q.zeros p p' Z a a' :=
  inf_le_inf (inf_le_inf_left _ (antitone_horizontalVanishing k)) (antitone_horizontalVanishing h)

theorem zeros_inf (h : a ≤ b) : Q.zeros p p' Z a a' ⊓ Q.horizontalVanishing p b = Q.zeros p p' Z b a' := by
  rw [zeros, inf_assoc, inf_eq_right.2 (antitone_horizontalVanishing h), zeros]

def rank (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (t : ℝ) : ℝ := surplus (av C) (t - 1)

theorem rank_sub (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (h : s ≤ t) : rank C s - rank C t ∈ Set.Icc ((t - s) * rho C t) ((t - s) * rho C s) := by
  simpa only [sub_sub_sub_cancel_right, rank, rho] using surplus_sub (av C) (sub_le_sub_right h 1)

theorem Small.rank_eq_zero (k : Q.Small S C) (h : 1 ≤ t) : rank C t = 0 :=
  surplus_of_le (k.av_mem_Icc_neg_quarter_zero.2.trans (anchor_mono (sub_nonneg.2 h)))

namespace Frame
variable (f : Q.Frame S p p' c) (k : Q.Small S C) (z : Q.IsCurve Z m)
include f k z

theorem bounded (a a' : ℝ) : Q.Bounded c C (a + a' + m) (Q.sections S C ⊓ Q.zeros p p' Z a a') := by
  have fin : extendedHeight (Q.sections S C ⊓ Q.zeros p p' Z a a') ≠ ∞ := ht_inf_ne (ht_ne_of_zero k.ht_sections)
    (ht_inf_ne (ht_inf_ne ((ht_left _).trans_ne z.ht) (ht_ne_of_zero (eht_horizontalVanishing f.snd _))) (ht_ne_of_zero (eht_horizontalVanishing f.fst _)))
  refine ⟨fin, fun s lt ε e => ?_⟩
  have pos := half_pos (sub_pos.2 lt)
  filter_upwards [z.lies (insert p (insert p' S)) _ pos,
    eventually_mul_le ((extendedHeight (Q.sections S C ⊓ Q.zeros p p' Z a a')).toReal + 1) (mul_pos pos e)] with δ lies le B far
  have x := f.mul_gap_le k far.toThin (a := a) (a' := a') s fin (by unfold zeros; order)
    (((lies c B far).emb Host.isEmb_left).mono (by unfold zeros; order) le_rfl)
  have H := (extendedHeight (Q.sections S C ⊓ Q.zeros p p' Z a a')).toReal_nonneg
  have m0 := far.mass_pos.le
  refine le_of_mul_le_mul_left ?_ pos
  linarith [far.div_le H, mul_le_mul_of_nonneg_left le m0, mul_le_mul_of_nonneg_left far.slack_le m0,
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg H (far.pos.le.trans far.thick)) m0) (far.mass_le_quarter.trans (by norm_num))]

private theorem len_sub_le (a0 : 0 ≤ a) (le : a ≤ b) (a' : ℝ) : GaussianFoundations.rk (Q.sections S C ⊓ Q.zeros p p' Z a a') - rank C (a + a' + m) ≤
    GaussianFoundations.rk (Q.sections S C ⊓ Q.zeros p p' Z b a') - rank C (b + a' + m) := by
  refine le_of_second_order (g := fun a => GaussianFoundations.rk (Q.sections S C ⊓ Q.zeros p p' Z a a') - rank C (a + a' + m))
    (n := fun a => rho C (a + a' + m)) le fun s t s0 st _ => ?_
  have := (f.bounded k z s a').sparse f.fst k s t (a0.trans s0) st
  rw [inf_assoc, inf_assoc, zeros_inf le_rfl, zeros_inf st] at this
  linarith [(rank_sub C (s := s + a' + m) (t := t + a' + m) (by linarith)).1]

private theorem le_len (a0 : 0 ≤ a) (a0' : 0 ≤ a') (half : a' ≤ 1 / 2) :
    rank C (a + a' + m) ≤ GaussianFoundations.rk (Q.sections S C ⊓ Q.zeros p p' Z a a') := by
  have := f.len_sub_le k z le_rfl a0 a'
  rw [zeros, horizontalVanishing_of_nonpos f.fst le_rfl, inf_top_eq, rank,
    surplus_of_ge total_eq ((anchor_mono (by linarith [z.le])).trans k.av_mem_Icc_neg_quarter_zero.1)] at this
  have x (X Y : W.Sub Unit) : GaussianFoundations.rk X + GaussianFoundations.rk Y ≤ GaussianFoundations.rk (X ⊓ Y) + 1 := by linarith [len_modular X Y, len_le_one (X ⊔ Y)]
  have y := x (left Z) (Q.horizontalVanishing p' a')
  rw [embL.rk_eq, embL.rk_eq, z.len_eq, Q.len_ord f.snd a0' (by linarith)] at y
  linarith [k.le_len_sections, x (Q.sections S C) (left Z ⊓ Q.horizontalVanishing p' a')]

theorem len_sections (a0 : 0 ≤ a) (a0' : 0 ≤ a') : GaussianFoundations.rk (Q.sections S C ⊓ Q.zeros p p' Z a a') = rank C (a + a' + m) := by
  have m0 := z.nonneg
  refine le_antisymm ?_ ?_
  · have := f.len_sub_le k z a0 (le_add_of_nonneg_right zero_le_one) a'
    rw [k.rank_eq_zero (t := a + 1 + a' + m) (by linarith), ← zeros_inf (le_refl (a + 1)), horizontalVanishing_of_one_le f.fst (by linarith)] at this
    simpa using this
  obtain h | h := le_total a' (1 / 2)
  · exact f.le_len k z a0 a0' h
  obtain h' | h' := le_total a (1 / 2)
  · rw [zeros_comm, add_comm a]; exact f.symm.le_len k z a0' a0 h'
  · exact (k.rank_eq_zero (by linarith)).trans_le (GaussianFoundations.rk_nonneg _)

end Frame
end FiniteCoverTheory.DivisibilityMarkings.Av.Surface
