import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.CauchyEstimates
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.RationalPointNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.LegendreRelation
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RelativeBounds

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (tc zc rc rq pt)
open MvPowerSeries (coeff)
local notation "𝔱" => (2 * Real.pi * Complex.I : ℂ)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f f' : E → ℂ} {p : E} {h h' : ℝ}
def IsAnalyticBetweenExp (h : ℝ) (f : E → ℂ) (p : E) : Prop := AnalyticAt ℂ f p ∧ f p ≠ 0 ∧ |Real.log ‖f p‖| ≤ h
theorem IsAnalyticBetweenExp.mono (a : IsAnalyticBetweenExp h f p) (l : h ≤ h') : IsAnalyticBetweenExp h' f p := ⟨a.1, a.2.1, a.2.2.trans l⟩
theorem IsAnalyticBetweenExp.le (a : IsAnalyticBetweenExp h f p) : ‖f p‖ ≤ Real.exp h := (Real.log_le_iff_le_exp (norm_pos_iff.2 a.2.1)).1 (le_of_abs_le a.2.2)
theorem IsAnalyticBetweenExp.ge (a : IsAnalyticBetweenExp h f p) : Real.exp (-h) ≤ ‖f p‖ := (Real.le_log_iff_exp_le (norm_pos_iff.2 a.2.1)).1 (neg_le_of_abs_le a.2.2)
theorem IsAnalyticBetweenExp.mul (a : IsAnalyticBetweenExp h f p) (b : IsAnalyticBetweenExp h' f' p) : IsAnalyticBetweenExp (h + h') (fun x => f x * f' x) p := ⟨a.1.mul b.1, mul_ne_zero a.2.1 b.2.1, by
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a.2.1) (norm_ne_zero_iff.2 b.2.1)]; exact (abs_add_le _ _).trans (add_le_add a.2.2 b.2.2)⟩
theorem IsAnalyticBetweenExp.inv (a : IsAnalyticBetweenExp h f p) : IsAnalyticBetweenExp h (fun x => (f x)⁻¹) p := ⟨a.1.inv a.2.1, inv_ne_zero a.2.1, by rw [norm_inv, Real.log_inv, abs_neg]; exact a.2.2⟩
theorem IsAnalyticBetweenExp.pow (a : IsAnalyticBetweenExp h f p) (i : ℕ) : IsAnalyticBetweenExp (i * h) (fun x => f x ^ i) p := ⟨a.1.pow i, pow_ne_zero _ a.2.1, by
  rw [norm_pow, Real.log_pow, abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left a.2.2 i.cast_nonneg⟩
theorem IsAnalyticBetweenExp.one {r : ℂ} (a : ‖r‖ = 1) : IsAnalyticBetweenExp 0 (fun _ => r) p := ⟨analyticAt_const, norm_ne_zero_iff.1 (a ▸ one_ne_zero), by simp [a]⟩
theorem IsAnalyticBetweenExp.prod {J : Type} {f : J → E → ℂ} (t : Finset J) (e : J → ℕ) (a : ∀ i, IsAnalyticBetweenExp h (f i) p) : IsAnalyticBetweenExp ((∑ i ∈ t, e i : ℕ) * h) (fun x => ∏ i ∈ t, f i x ^ e i) p := by
  induction t using Finset.cons_induction with
  | empty => simpa using IsAnalyticBetweenExp.one (p := p) norm_one
  | cons i t n q => simpa only [Finset.prod_cons, Finset.sum_cons, Nat.cast_add, add_mul] using ((a i).pow _).mul q
theorem lo_of {C ι : Type} [Ring C] [Fintype ι] [DecidableEq ι] (β : C →+* Matrix ι ι ℂ) {G G' Z : C} (a : Up 0 h (β G')) (b : Rel h' h (β Z) (β G))
    (e : G' * G + Z = 1) : Lo h' (h + 1) (β G) := by
  have := a.mul (β G)
  rw [Matrix.one_mul] at this
  have := this.add b
  rwa [zero_add, ← map_mul, ← map_add, e, map_one] at this
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
abbrev ParameterSpace (n g : ℕ) := (Fin n → ℂ) × Fl g
variable (c) in
structure Gd (z : Φ.T) (h : ℝ) {j : ℕ} (x : c.FlatFrameBlockIndex j) (p : ParameterSpace n g) : Prop where
  mem : Φ.sec z p.1 ∈ Φ.T
  form : ∀ s, IsAnalyticBetweenExp h (fun p : ParameterSpace n g => form Φ (c.gens.A s) p.2 (Φ.sec z p.1)) p
  shp : IsAnalyticBetweenExp h (fun p : ParameterSpace n g => shp Φ z p.2) p
  psi : IsAnalyticBetweenExp h (fun p : ParameterSpace n g => Φ.Ψ Φ.o p.2 (Φ.sec z p.1) 0) p
  Y : IsAnalyticBetweenExp h (fun p : ParameterSpace n g => BlockFunction x (Φ.sec z p.1)) p
  fn : ∀ s, IsAnalyticBetweenExp h (fun p : ParameterSpace n g => c.gens.fn s p.2 (Φ.sec z p.1)) p
theorem tendsto_pow_level_atTop : Tendsto (fun j => l ^ c.ν j) c.UU atTop := tendsto_atTop_mono' _ ((c.ν_eq.and (c.Q_top.eventually_ge_atTop 1)).mono fun j a =>
  (Nat.pow_le_pow_iff_left two_ne_zero).1 (((Nat.pow_le_pow_right a.2 (by have := c.lam_ge; omega)).trans a.1.1).trans_eq (pow_mul' _ _ _))) c.Q_top
theorem unit8 (j) : IsUnit (8 : c.Zn j) := by
  have := (ZMod.isUnit_iff_coprime (2 ^ 3) (l ^ c.ν j)).2 (Nat.Coprime.pow _ _ (Nat.coprime_two_left.2 c.std.2.1.b_dvd.1))
  exact_mod_cast this
theorem exists_good_off_small_set {z : Φ.T} (hz : z ∈ c.Z) {ε : ℝ} (e0 : 0 < ε) : ∃ h r : ℝ, 0 ≤ h ∧ 0 < r ∧ r ≤ 1 ∧ ∀ᶠ j in c.UU, ∃ B : Finset (c.FlatFrameBlockIndex j),
    (B.card : ℝ) ≤ ε * card (c.FlatFrameBlockIndex j) ∧ ∀ x ∉ B, ∀ p ∈ closedBall (0, px x) r, c.Gd z h x p := by
  have f := c.std.2.1
  have s0 := (f.chart.2 z z.2).2.1
  obtain ⟨a, ⟨x₁, a₁⟩, x₂, a₂⟩ := MumfordTateTateForms.LU.analyticAt_and_exists_ne_zero f z.2
  let F : Option (Fin c.gens.κ) ⊕ Option Bool → ParameterSpace n g → ℂ := Sum.elim (fun s p => form Φ (c.gens.A s) p.2 (Φ.sec z p.1)) fun t =>
    t.elim (fun p => shp Φ z p.2) fun t p => Φ.Ψ Φ.o ((cond t 8 1 : ℂ) • p.2) (Φ.sec z p.1) 0
  obtain ⟨M, r₀, M1, -, an, H⟩ := MumfordTateTateForms.LU.most_ball F (by
    rintro (s | _ | t) x
    exacts [MumfordTateTateForms.LU.analyticAt_form_section f z.2 _ x, (a x).comp (f := Prod.snd) (x := (0, x)) analyticAt_snd, (MumfordTateTateForms.LU.analyticAt_psi_comp_section f z.2 Φ.o ((cond t 8 1 : ℂ) • x)).comp (f := fun p : ParameterSpace n g => (p.1, (cond t 8 1 : ℂ) • p.2)) (x := (0, x))
      (analyticAt_fst.prod (analyticAt_const.fun_smul analyticAt_snd))]) (by
    rintro (s | _ | t)
    · simpa [F, s0] using c.gens.ne s z hz
    · exact ⟨x₁, a₁⟩
    · exact ⟨(cond t 8 1 : ℂ)⁻¹ • x₂, by cases t <;> simpa [F, s0, smul_smul] using a₂⟩)
  obtain ⟨η, r, η0, η1, r0, rr, r1, H⟩ := H (ε / 2) (half_pos e0)
  obtain ⟨r', r2, T⟩ := nhds_basis_closedBall.mem_iff.1 (MumfordTateTateForms.LU.sec_mem f z.2)
  have l₁ := Real.log_nonneg M1
  have l₂ := Real.log_nonpos η0.le η1
  refine ⟨2 * (Real.log M - Real.log η), min r r', by linarith, lt_min r0 r2, (min_le_left _ _).trans r1, (c.tendsto_pow_level_atTop.eventually H).mono fun j H => ?_⟩
  obtain ⟨B, hB⟩ := (Set.toFinite {x : c.FlatFrameBlockIndex j | ∃ s, ∃ p ∈ closedBall (0, rc (pt _ x)) r, ‖F s p‖ < η}).exists_finset_coe
  rw [← hB, Set.ncard_coe_finset] at H
  have b : ∀ x ∉ B, ∀ s, ∀ p ∈ closedBall (0, rc (pt _ x)) r, IsAnalyticBetweenExp (Real.log M - Real.log η) (F s) p := fun x n s p m => by
    obtain ⟨u, w⟩ := an s _ (MumfordTateTateForms.LU.norm_pt x).1 p (closedBall_subset_closedBall rr m)
    have q : η ≤ ‖F s p‖ := not_lt.1 fun q => n (hB.ge ⟨s, p, m, q⟩)
    exact ⟨u, norm_pos_iff.1 (η0.trans_le q), abs_le.2 ⟨by linarith [Real.log_le_log η0 q], by linarith [Real.log_le_log (η0.trans_le q) w]⟩⟩
  have inj : Function.Injective fun x : c.FlatFrameBlockIndex j => 8 • x := fun x y e => funext fun s => (unit8 j).mul_left_cancel (by simpa using congrFun e s)
  refine ⟨B ∪ B.preimage _ inj.injOn, ?_, fun x n p m => ?_⟩
  · have : (B ∪ B.preimage _ inj.injOn).card ≤ B.card + B.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_le_card_of_injOn _ (fun x m => Finset.mem_preimage.1 m) inj.injOn) _)
    rw [card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]; linarith [Nat.cast_add (R := ℝ) _ _ ▸ Nat.cast_le.2 this]
  rw [Finset.mem_union, not_or, Finset.mem_preimage] at n
  have q := fun s => b _ n.2 s p (closedBall_subset_closedBall (min_le_left _ _) m)
  have d : dist p.1 0 ≤ min r r' := (le_max_left _ _).trans m
  have y := b _ n.1 (.inr (some true)) (p.1, rc (pt _ x)) (max_le (d.trans (min_le_left _ _)) (by simpa using r0.le))
  have e : rq (l ^ c.ν j) (8 • fun i => ((x i).val : ℤ)) = (8 : ℂ) • rc (pt _ x) := by ext; simp [rq, rc, pt, mul_div_assoc, -ZMod.natCast_val]
  refine ⟨T (d.trans (min_le_right _ _)), fun s => (q (.inl s)).mono (by linarith), (q (.inr none)).mono (by linarith),
    .mono (by simpa [F] using q (.inr (some false))) (by linarith), .mono ?_ (show Real.log M - Real.log η ≤ _ by linarith), fun s => ?_⟩
  · simp only [BlockFunction, Raw.Y, e]
    exact ⟨y.1.comp (f := fun p : ParameterSpace _ g => (p.1, rc (pt _ x))) (x := p) (analyticAt_fst.prod analyticAt_const), y.2⟩
  · simp only [c.gens.fn_eq, two_mul, div_eq_mul_inv]; exact (q (.inl (some s))).mul (q (.inl none)).inv

variable {v : Win c.F} {m : SignedMove} {o : BoxSides c.b (Fin n)} {j : ℕ} {ε r a : ℝ} {μ : ℕ}
variable (v o) in
def cost (μ : ℕ) (r : ℝ) (j : ℕ) : ℝ := (n * μ + c.wt (Rc.pw v 1) j : ℕ) * -Real.log r + c.wt (Rc.pw v 1) j * c.τ j ^ 2 + 2 * Real.log (card ((FrameJetIndex v o).ι j))
variable (F : Flt v m o j) {B : Finset (c.FlatFrameBlockIndex j)} {G : c.Gx.ι j × c.FlatFrameBlockIndex j → SS (g + g) n} (hB : (B.card : ℝ) ≤ ε * card (c.FlatFrameBlockIndex j))
theorem Flt.up₀ (r0 : 0 < r) (r1 : r ≤ 1) (om : ∀ i, o.e j i ≤ μ)
    (h : ∀ b, G b = 0 ∨ ∃ H, G b = bi (px b.2) H ∧ ∀ p ∈ closedBall (0, px b.2) r, AnalyticAt ℂ H p ∧ ‖H p‖ ≤ Real.exp a) : MumfordTateTateForms.N.Up 0 (a + cost v o μ r j) (F.β G) := by
  haveI := (FrameJetIndex v o).ne j
  refine (MumfordTateTateForms.N.up_of_entries (h := a + (n * μ + c.wt (Rc.pw v 1) j : ℕ) * -Real.log r + c.wt (Rc.pw v 1) j * c.τ j ^ 2) fun y x => ?_).mono le_rfl (by rw [cost]; linarith)
  rw [Real.exp_add]
  refine F.ent G _ (Real.exp_pos _).le (fun b d i l q => ?_) y x
  obtain e | ⟨H, e, u⟩ := h b <;> rw [e]
  · simpa using (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_log r0, inv_pow, ← div_eq_mul_inv]
    refine (bi_le r0 u d i).trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (pow_le_pow_of_le_one r0.le r1 (add_le_add ?_ l)))
    rw [Finsupp.degree_eq_sum]; simpa using Finset.sum_le_card_nsmul Finset.univ i μ fun s _ => (q s).le.trans (om s)
include hB
theorem Flt.off (h : ∀ b, b.2 ∉ B → G b = 0) {κ : Type} [Fintype κ] (s : Matrix κ _ ℂ) (a : ℝ) : Rel (ε * card ((FrameJetIndex v o).ι j)) a (F.β G) s := by
  refine (Rel.of_rank _ s a).mono ?_ le_rfl
  rw [show G = (fun b => if b.2 ∈ B then 1 else 0) * G from funext fun b => by by_cases q : b.2 ∈ B <;> simp [q, h], map_mul]
  refine (Nat.cast_le.2 (rank_mul_le_left _ _)).trans (le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (card_pos (α := c.FlatFrameBlockIndex j))))
  refine le_trans (by exact_mod_cast F.rk B) ((mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (card ((FrameJetIndex v o).ι j)))).trans_eq (by ring))
theorem Flt.up (r0 : 0 < r) (r1 : r ≤ 1) (om : ∀ i, o.e j i ≤ μ)
    (h : ∀ b, b.2 ∉ B → ∃ H, G b = bi (px b.2) H ∧ ∀ p ∈ closedBall (0, px b.2) r, AnalyticAt ℂ H p ∧ ‖H p‖ ≤ Real.exp a) :
    MumfordTateTateForms.N.Up (ε * card ((FrameJetIndex v o).ι j)) (a + cost v o μ r j + 1) (F.β G) := by
  have := (F.up₀ (G := fun b => if b.2 ∈ B then 0 else G b) (a := a) r0 r1 om fun b => by
    split_ifs with q; exacts [.inl rfl, .inr (h b q)]).add (F.off (G := fun b => if b.2 ∈ B then G b else 0) hB (fun b q => if_neg q) _ _)
  rwa [zero_add, ← map_add, show _ + _ = G from funext fun b => by by_cases q : b.2 ∈ B <;> simp [q]] at this
theorem Flt.lo (r0 : 0 < r) (r1 : r ≤ 1) (om : ∀ i, o.e j i ≤ μ) (h : ∀ b, b.2 ∉ B → ∃ H, G b = bi (px b.2) H ∧ ∀ p ∈ closedBall (0, px b.2) r, IsAnalyticBetweenExp a H p) :
    MumfordTateTateForms.N.Lo (ε * card ((FrameJetIndex v o).ι j)) (a + cost v o μ r j + 1) (F.β G) := by
  choose! H e u using h
  refine lo_of F.β (F.up₀ (G := fun b => if b.2 ∈ B then 0 else bi (px b.2) fun p => (H b p)⁻¹) (a := a) r0 r1 om fun b => ?_)
    (F.off (G := fun b => if b.2 ∈ B then 1 else 0) hB (fun b q => if_neg q) _ _) (funext fun b => ?_)
  · by_cases q : b.2 ∈ B
    exacts [.inl (if_pos q), .inr ⟨_, if_neg q, fun p m => ⟨(u b q p m).inv.1, (u b q p m).inv.le⟩⟩]
  by_cases q : b.2 ∈ B
  · simp [q]
  · have w := u b q _ (mem_closedBall_self r0.le)
    simp only [Pi.add_apply, Pi.mul_apply, if_neg q, add_zero, e b q, ← bi_mul w.inv.1 w.1]
    exact (bi_congr (mem_of_superset (closedBall_mem_nhds _ r0) fun p m => inv_mul_cancel₀ (u b q p m).2.1)).trans ((bi_const 1).trans (by simp))
omit hB
theorem analytic_size_le_cost {μ : ℕ → ℕ} {et : ℕ → ℝ} (l : Le' (c := c) 3 (μ ·) et) (bd : Bud c.b et) (w : ∀ᶠ j in c.UU, c.wt (Rc.pw v 1) j ≤ μ j) (h r : ℝ) :
    ∀ᶠ j in c.UU, h * (μ j * c.τ j ^ 2) + cost v o (μ j) r j + 1 ≤ 2 * et j := by
  obtain ⟨C, s⟩ := (FrameJetIndex v o).small
  have t := tendsto_natCast_atTop_atTop (R := ℝ).comp c.τ_top
  filter_upwards [l, w, s, c.H₀_ge, t.eventually_ge_atTop (|h| + (n + 1) * |Real.log r| + 1), t.eventually_ge_atTop (2 * |C| + 1)] with j l w s H a b
  rw [cost, Nat.cast_add, Nat.cast_mul]
  have w' : (c.wt (Rc.pw v 1) j : ℝ) ≤ μ j := Nat.cast_le.2 w
  have := bd j
  have H1 := c.b.ge j
  simp only [Function.comp] at a b
  generalize (c.τ j : ℝ) = τ, c.b.H₀ j = H₀ at *
  have m0 : (0 : ℝ) ≤ μ j := Nat.cast_nonneg _
  have t1 : 1 ≤ τ := by linarith [abs_nonneg C]
  have t2 : τ ≤ τ ^ 2 := le_self_pow₀ t1 two_ne_zero
  have x0 : 0 ≤ μ j * τ ^ 2 := by positivity
  have p₁ := mul_le_mul_of_nonneg_right (le_abs_self h) x0
  have p₂ : (n * μ j + c.wt (Rc.pw v 1) j) * -Real.log r ≤ (n + 1) * (μ j * τ ^ 2) * |Real.log r| :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [mul_nonneg (add_nonneg n.cast_nonneg zero_le_one) (mul_nonneg m0 (sub_nonneg.2 (t1.trans t2)))]) (abs_nonneg _))
  have p₃ := mul_le_mul_of_nonneg_right w' (sq_nonneg τ)
  have p₄ := mul_le_mul_of_nonneg_right a x0
  have p₅ := mul_le_mul_of_nonneg_right ((b.trans t2).trans H) (zero_le_one.trans H1)
  have p₆ := mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans H1)
  nlinarith
end Cx

end TranscendenceDegreeOne.E
