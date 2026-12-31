import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.MetricDeformation

noncomputable section
namespace FormsAsCovers.Summit.Height.Step
open Filter TensorProduct Scope
open Real (exp log exp_pos)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)
open PowerSeries (coeff)
variable {P I ι : Type} [Divisors P] [Fintype ι] {S : Scope P I} {f g u v w : I → P → ℝ} {M N : Matrix (Option ι) (Option ι) S.C} {M' N' : Matrix ι ι S.C} {ξ x η n : S.A} {j : ℕ}
  {U : P → ℝ} {B D : ℕ → P → ℝ}

theorem z_nonneg (p) : 0 ≤ S.z p := S.unit.choose_spec.2.2 ▸ le_max_right ..
theorem z_div : S.z ∈ (whole P).Div := let ⟨_, a, _, e⟩ := S.unit; e ▸ Tests.Space.mem_div (Y := whole P) (a.max .zero)
theorem slow_mul (l : I → ℕ) (c : ℝ) : Slow l fun i => c * l i := slow_of_le |c| 1 fun i => by simp [mul_add]

variable (S) in
def level (c : ℝ) (l : ℕ) (p : P) := c * l * S.z p
variable (S) in
def per (D : ℕ → P → ℝ) (i : I) (p : P) := D (S.l i) p / S.z p

theorem level_mem (c) : level S c ∈ growing P := moderate_smul (slow_mul id c) (moderate_const z_div)

theorem per_mem (m : D ∈ growing P) (a : level S (-4) ≤ D) (b : D ≤ level S 1) : per S D ∈ S.reals ∧ S.greens.a (re S (per S D)) = S.cl (D <| S.l ·) := by
  have le (n : ℕ) p : |D n p| ≤ 4 * (n + 2) ^ 1 * S.z p := by
    have := a n p; have := b n p; have := z_nonneg (S := S) p; unfold level at *; exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨reals_growing m _ _ le, (a_real (reals_growing m _ _ le)).trans (congrArg _ (funext₂ fun i p => mul_div_cancel_of_imp' fun z => by simpa [z] using le _ p))⟩

theorem re_eq (a : f ∈ S.reals) (b : g ∈ S.reals) (C : ℝ) (h : ∀ᶠ x in S.filter, 0 < S.z x.2 → |f x.1 x.2 - g x.1 x.2| ≤ C * exp (-S.l x.1)) : re S f = re S g :=
  sub_eq_zero.1 <| (map_sub ..).symm.trans <| (co_eq_zero (coords_real (sub_mem a b))).2 (tiny_of_exp one_pos C 0 (by simpa [-Complex.ofReal_sub] using h))

theorem tiny_add {f g : I → P → ℂ} (a : S.Tiny f) (b : S.Tiny g) : S.Tiny (f + g) := fun k => ((a (k + 1)).and (b (k + 1))).mono fun x h p =>
  (norm_add_le_of_le (h.1 p) (h.2 p)).trans (by rw [pow_succ]; field_simp; linarith [(S.l x.1).cast_nonneg (α := ℝ)])

theorem tiny_near {t : I → P → ℂ} (a : S.Tiny fun i p => t i p - f i p) (C : ℝ) (h : ∀ᶠ x in S.filter, 0 < S.z x.2 → |f x.1 x.2 - g x.1 x.2| ≤ C * exp (-S.l x.1)) : S.Tiny fun i p => t i p - g i p := by
  convert tiny_add a (tiny_of_exp (f := fun i p => (f i p - g i p : ℝ)) one_pos C 0 (by simpa [-Complex.ofReal_sub] using h)); simp

theorem co_eq {f g} (a : f ∈ S.coords) (b : g ∈ S.coords) : S.co f = S.co g ↔ S.Tiny (f - g) := by rw [← co_eq_zero (sub_mem a b), map_sub, sub_eq_zero]

theorem late (c : ℝ) : ∀ᶠ x in S.filter, c ≤ S.l x.1 :=
  Scope.eventually_iff.2 ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun _ h _ e => .of_forall fun _ _ _ _ _ => e ▸ h)

theorem eventually_res {q : I × P → Prop} (le : D ≤ S.Δ) (h : ∀ᶠ x in S.filter, 0 < D (S.l x.1) x.2 → q x) : ∀ᶠ x in (S.restrict D).filter, q x :=
  Scope.eventually_iff.2 ((Scope.eventually_iff.1 h).mono fun _ h i e => (h i e).mono fun _ h p a b c => h p a (b.trans_le (le _ _)) c b)

theorem soft_le (u) : soft u ≤ exp u := Real.exp_le_exp.1 (by linarith [exp_soft u, Real.add_one_le_exp (exp u)])
theorem soft_neg (u) : soft u = u + soft (-u) := Real.exp_injective (by rw [Real.exp_add, exp_soft, exp_soft, Real.exp_neg]; field_simp; ring)
theorem gain_le {w v} (le : w ≤ v) : gain w v ≤ exp v - exp w := by linarith [exp_gain le, Real.add_one_le_exp (gain w v)]
theorem exp_near {a b : ℝ} (x : 0 ≤ a) (y : 0 ≤ b) : |exp (-a) - exp (-b)| ≤ |a - b| := by
  simpa using (convex_Ici 0).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (fun t _ => (hasDerivAt_neg' t).exp.hasDerivWithinAt) (by simp) y x

theorem abs_soft_clamp_add_sub_le_exp {l : ℝ} (p : 0 ≤ l) (u) : |soft (max (min u l) (-l)) + max (u - l) 0 - soft u| ≤ exp (-l) := by
  have low {u} (h : u ≤ -l) := And.intro (soft_nonneg u) ((soft_le u).trans (Real.exp_le_exp.2 h))
  have := low le_rfl; have := @low u; have := @low (-u); have := soft_neg u; have := soft_neg l
  clear low; grind

theorem neutral (m : f ∈ S.reals) (pos : 0 ≤ f) (C : ℝ) (h : ∀ᶠ x in S.filter, 0 < S.z x.2 → f x.1 x.2 ≤ C * exp (-S.l x.1)) : re S f = 0 ∧ ex S (fun i p => -f i p) = 1 :=
  ⟨(re_eq m (zero_mem _) C (by simpa [abs_of_nonneg (pos _ _)] using h)).trans (map_zero _), (re_eq (reals_exp (neg_mem m) (neg_nonpos.2 pos)) (one_mem _) C
    (h.mono fun x h p => .trans (by simpa [abs_of_nonneg (pos _ _)] using exp_near (pos x.1 x.2) le_rfl) (h p))).trans re_one⟩

theorem neutral_left (m : u ∈ S.reals) (h : ∀ i p, 0 < S.z p → u i p ≤ -S.l i) : re S (fun i p => soft (u i p)) = 0 ∧ ex S (fun i p => -soft (u i p)) = 1 :=
  neutral (reals_soft m) (fun _ _ => soft_nonneg _) 1 (.of_forall fun x p => by grw [soft_le, h _ _ p, one_mul])

theorem Ready.neutral {θ} (r : Ready M' N' x η n w u v θ) (D) (h : ∀ᶠ x in (S.restrict D).filter, 0 < S.z x.2 → v x.1 x.2 = w x.1 x.2 ∨ v x.1 x.2 ≤ 2 - S.l x.1) :
    re (S.restrict D) (fun i p => gain (w i p) (v i p)) = 0 ∧ ex (S.restrict D) (fun i p => -gain (w i p) (v i p)) = 1 :=
  Step.neutral (S := S.restrict D) (reals_gain (S := S) r.hv r.hw r.neg r.le) (fun _ _ => gain_nonneg (r.le _ _)) (exp 2) (h.mono fun x h p => (gain_le (r.le _ _)).trans <|
    (h p).elim (fun e => by rw [e, sub_self]; positivity) fun le => by grw [le, ← Real.exp_add]; exact sub_le_self _ (exp_pos _).le)

theorem map_coeff {A A' : Type} [CommRing A] [CommRing A'] [Algebra ℂ A] [Algebra ℂ A'] (π : A →ₐ[ℂ] A') (z ξ η σ) : π (coeff j (chern z ξ η σ)) = coeff j (chern (π z) (π ξ) (π η) (π σ)) :=
  congr(coeff j $(map_chern π z ξ η σ))

structure Split (M N : Matrix (Option ι) (Option ι) S.C) (M' : Matrix ι ι S.C) (ξ x η : S.A) (U : P → ℝ) : Prop where
  rays : Rays M N ξ η
  holo : Holo M' (N.submatrix some some) x η
  trace : M.trace = 1 ∧ N.trace = 1 ∧ M'.trace = 1
  shell : (M * N).trace = 0
  div : U ∈ (whole P).Div
  flat : x = -S.cl fun _ => U
  block : ∃ a ∈ S.coords, S.Tiny (fun i p => a i p - exp (-soft (U p / S.z p))) ∧ M.submatrix some some = S.co a • M'
  soft : ∃ e ∈ (whole P).Div, ξ = x + S.cl (fun _ => e) ∧ ∀ᶠ x in S.filter, e x.2 = if S.z x.2 = 0 then max (U x.2) 0 else S.z x.2 * soft (U x.2 / S.z x.2)
  log : ∃ f ∈ S.coords, S.HasLog f ∧ S.co f = (N.submatrix some some).trace

section
variable (S U B)
def top : ℕ → P → ℝ := ((fun _ => U) - level S 1) ⊔ 0
def clampConstBetweenLevels : ℕ → P → ℝ := (fun _ => U) ⊓ level S 1 ⊔ level S (-1)
def clampToLevel : ℕ → P → ℝ := B ⊓ 0 ⊔ level S (-4)
def low : ℕ → P → ℝ := (level S (-4) - (B + top S U)) ⊔ 0
end

theorem per_clampConstBetweenLevels {p} (z : 0 < S.z p) (i) : per S (clampConstBetweenLevels S U) i p = max (min (U p / S.z p) (S.l i)) (-S.l i) := by
  simp [per, clampConstBetweenLevels, level, ← max_div_div_right z.le, ← min_div_div_right z.le, neg_div, z.ne']
theorem per_clampToLevel {p} (z : 0 < S.z p) (i) : per S (clampToLevel S B) i p = max (min (per S B i p) 0) (-4 * S.l i) := by
  simp [per, clampToLevel, level, ← max_div_div_right z.le, ← min_div_div_right z.le, neg_div, z.ne']
theorem per_top {p} (z : 0 < S.z p) (i) : per S (B + top S U) i p = per S B i p + max (U p / S.z p - S.l i) 0 := by
  simp [per, top, level, ← max_div_div_right z.le, add_div, sub_div, z.ne']
theorem level_mono : Monotone (level S) := fun _ _ le n p => by have := z_nonneg (S := S) p; unfold level; gcongr
theorem level_zero : level S 0 = 0 := by ext; simp [level]

theorem clampToLevel_mem (m : B ∈ growing P) : clampToLevel S B ∈ growing P ∧ clampToLevel S B ≤ 0 ∧ per S (clampToLevel S B) ∈ S.reals ∧ S.greens.a (re S (per S (clampToLevel S B))) = S.cl (clampToLevel S B <| S.l ·) :=
  have g := growing_sup (growing_inf m (zero_mem _)) (level_mem (S := S) (-4))
  have neg : clampToLevel S B ≤ 0 := sup_le inf_le_right ((level_mono (by simp)).trans level_zero.le)
  ⟨g, neg, per_mem g le_sup_right (neg.trans (level_zero.ge.trans (level_mono zero_le_one)))⟩

namespace Split
variable (h : Split M N M' ξ x η U)
include h

theorem top_mem : top S U ∈ growing P := growing_sup (sub_mem (moderate_const h.div) (level_mem 1)) (zero_mem _)

section
variable (mB : B ∈ growing P) (neg : B ≤ 0) (bound : ∀ᶠ x in S.filter, U x.2 + B (S.l x.1) x.2 ≤ 2 * S.z x.2)
  (last : ∃ b ∈ S.coords, S.co b = N none none ∧ S.Tiny fun i p => b i p - exp (per S B i p))
  (shell : ∃ t ∈ S.coords, S.co t = (M' * N.submatrix some some).trace ∧ S.Tiny fun i p => t i p - exp (U p / S.z p + per S B i p))
include mB neg bound last shell

set_option maxHeartbeats 800000 in
theorem start (β : ∃ d ∈ moderate P S.l, S.cl d = S.cl (clampToLevel S (B + top S U) <| S.l ·) + η + -S.cl (top S U <| S.l ·) ∧ ∀ i p, 0 < S.z p → d i p ≠ 0 → per S (B + top S U) i p ≤ -4 * S.l i) :
    letI n := -S.cl (top S U <| S.l ·); letI w := per S (clampToLevel S B); letI u := per S (clampConstBetweenLevels S U); letI v := per S (clampToLevel S (B + top S U))
    Ready M' (N.submatrix some some) x η n w u v (2 * S.l ·) ∧ chern (S.greens.a 1) ξ η (mixed S.greens.a M N) = value M' (N.submatrix some some) x η n w u v := by
  have mU : (fun _ => U) ∈ growing P := moderate_const h.div
  have gu : clampConstBetweenLevels S U ∈ growing P := growing_sup (growing_inf mU (level_mem 1)) (level_mem _)
  obtain ⟨hu, au⟩ := per_mem (S := S) gu (le_sup_of_le_right (level_mono (by simp))) (sup_le inf_le_right (level_mono (by simp)))
  obtain ⟨⟨-, nw, hw, -⟩, -, -, hv, av⟩ := And.intro (clampToLevel_mem (S := S) mB) (clampToLevel_mem (S := S) (add_mem mB h.top_mem))
  replace nw : per S (clampToLevel S B) ≤ 0 := fun i p => div_nonpos_of_nonpos_of_nonneg (nw _ p) (z_nonneg p)
  replace neg i p : per S B i p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg _ p) (z_nonneg p)
  replace bound : ∀ᶠ x in S.filter, 0 < S.z x.2 → U x.2 / S.z x.2 + per S B x.1 x.2 ≤ 2 ∧ (2 : ℝ) ≤ S.l x.1 ∧ per S B x.1 x.2 ≤ 0 :=
    (bound.and (late 2)).mono fun x b z => ⟨by rw [per, ← add_div, div_le_iff₀ z]; exact b.1, b.2, neg _ _⟩
  have both {a b l : ℝ} (h : a = b ∨ a ≤ -l ∧ b ≤ -l) : |exp a - exp b| ≤ 1 * exp (-l) := h.elim (by simp [·, Real.exp_nonneg]) fun h =>
    abs_sub_le_of_nonneg_of_le (exp_pos _).le (by simp [h.1]) (exp_pos _).le (by simp [h.2])
  have ew := reals_exp hw nw
  have corner : (N.submatrix some some).trace = 1 - N none none := by simp [← h.trace.2.1, Matrix.trace]
  have right : (N.submatrix some some).trace = 1 - ex S (per S (clampToLevel S B)) := by
    obtain ⟨b, m, e, tiny⟩ := last
    rw [corner, ← e]; exact congrArg _ ((co_eq m (coords_real ew)).2 (tiny_near tiny 1 (bound.mono fun x b z => both (by have := b z; rw [per_clampToLevel z]; clear * - this; grind))))
  have r : Ready M' (N.submatrix some some) x η (-S.cl (top S U <| S.l ·)) (per S (clampToLevel S B)) (per S (clampConstBetweenLevels S U)) (per S (clampToLevel S (B + top S U))) (2 * S.l ·) := by
    refine ⟨hu, hv, hw, nw, fun i p => div_le_div_of_nonneg_right (max_le_max_right _ (min_le_min_right _ (le_add_of_nonneg_right (le_max_right ..)))) (z_nonneg p), ?_, h.trace.2.2, right,
      shell.imp fun t => .imp_right <| .imp_right fun tiny => tiny_near tiny 1 (bound.mono fun x b z => both (by have := b z; rw [per_clampToLevel z, per_clampConstBetweenLevels z, per_top z]; clear * - this; grind)),
      ⟨_, moderate_comp (add_mem (sub_mem gu mU) h.top_mem) S.l, by rw [au, h.flat, sub_neg_eq_add, ← sub_eq_add_neg, ← map_sub, ← map_add]; rfl, fun i p z ne => ?_⟩,
      β.imp fun d k => ⟨k.1, av ▸ k.2.1, fun i p z ne => by have := k.2.2 i p z ne; have pl := (S.l i).cast_nonneg (α := ℝ); rw [per_clampToLevel z]; clear * - this pl; grind⟩⟩
    · obtain ⟨f, m, ⟨d, md, k, near⟩, e⟩ := h.log
      rw [right, ← re_one, ← map_sub] at e
      refine ⟨d, md, k, fun j => ((near (j + 1)).and ((co_eq m (coords_real (sub_mem (one_mem _) ew))).1 e (k + (j + 1)))).mono fun ⟨i, p⟩ c z => ?_⟩
      have two : 2 ≤ (S.l i + 2 : ℝ) := by simp
      have b := (abs_norm_sub_norm_le _ _).trans (c.2 z); have a := c.1 z
      simp only [Pi.sub_apply, Pi.one_apply] at a b ⊢; generalize (S.l i + 2 : ℝ) = l at a b two ⊢
      have half : 2 * (1 / l ^ (j + 1)) ≤ 1 / l ^ j := by rw [pow_succ]; field_simp; exact two
      rw [pow_add, ← div_div, div_right_comm, le_div_iff₀ (by positivity)] at b
      have c := abs_le.1 ((le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith))).trans b)
      grw [← le_abs_self] at b; exact ⟨by linarith, by linarith⟩
    have pl : 0 ≤ S.l i * S.z p := by positivity
    rw [per, div_le_iff₀ z]; simp only [clampConstBetweenLevels, top, level, Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply, Pi.zero_apply, neg_mul, one_mul] at ne ⊢; clear * - ne pl; grind
  refine ⟨r, ?_⟩
  obtain ⟨g₀, g₁⟩ : re S _ = 0 ∧ ex S _ = 1 := r.neutral S.Δ (bound.mono fun x b z => by have := b z; rw [per_clampToLevel z, per_clampToLevel z, per_top z]; clear * - this; grind)
  obtain ⟨⟨e, de, eξ, soft⟩, a, ma, tiny, block⟩ := And.intro h.soft h.block
  have e₁ := reals_exp (neg_mem (reals_soft hu)) fun i p => neg_nonpos.2 (soft_nonneg _)
  have sum : Step.left x (per S (clampConstBetweenLevels S U)) + S.cl (top S U <| S.l ·) = ξ := by
    rw [eξ, add_assoc, add_right_inj, show S.greens.a (re S _) = _ from a_real (reals_soft hu), ← sub_eq_zero, ← map_add, ← map_sub]
    refine cl_small (sub_mem (add_mem (reals_soft hu).2.1 (moderate_comp h.top_mem S.l)) (moderate_const de)) (small_of_exp one_pos 1 0 (soft.mono fun ⟨i, p⟩ e => ?_))
    obtain z | z := (z_nonneg (S := S) p).eq_or_lt
    · simp [← z, top, level, e]
    have := abs_soft_clamp_add_sub_le_exp (S.l i).cast_nonneg (U p / S.z p)
    rw [← per_clampConstBetweenLevels z, ← mul_le_mul_iff_left₀ (abs_pos.2 z.ne'), ← abs_mul] at this
    simpa [e, z.ne', top, level, abs_of_pos z, sub_mul, add_mul, max_mul_of_nonneg _ _ z.le, mul_comm (S.z p)] using this
  obtain ⟨holds, dec⟩ := r.holds h.holo.1 fun _ => by dsimp; positivity
  rw [value]; simp only [Step.right, g₀, map_zero, add_zero] at holds ⊢
  set m := state M' _ _ _ _
  have eB : m.B = N.submatrix some some := by simp only [m, state, g₁, one_smul]
  have eA : m.A = M.submatrix some some := .symm <| block.trans <| congrArg (· • _) <| (co_eq ma (coords_real e₁)).2 <| tiny_near tiny 1 <| .of_forall fun ⟨i, p⟩ z => by
    have pl := (S.l i).cast_nonneg (α := ℝ)
    dsimp; rw [per_clampConstBetweenLevels z]
    obtain le | le := le_total (U p / S.z p) (S.l i)
    · exact (exp_near (soft_nonneg _) (soft_nonneg _)).trans (by simpa [le, abs_sub_comm] using abs_soft_clamp_add_sub_le_exp pl (U p / S.z p))
    exact both (.inr ⟨neg_le_neg (le.trans (le_soft _)), neg_le_neg (.trans (by simp [le]) (le_soft _))⟩)
  have diff : ξ - 0 = Step.left x (per S (clampConstBetweenLevels S U)) - -S.cl (top S U <| S.l ·) := by rw [← sum]; ring
  rw [← Monad.Holds.chern_flat (m := m) ⟨eA ▸ ray_sub h.rays.left _, holds.right, holds.agree, holds.trace, diff ▸ holds.flat_a,
      by simpa [Monad.b, eB, corner] using (ray_sub h.rays.right fun _ : Unit => none).2 1 1, holds.slope, by simpa only [add_sub_assoc, diff] using holds.log⟩
    ⟨h.rays.1, h.rays.2, h.rays.3, ⟨h.trace.1, h.trace.2.1⟩, mul_eq_zero_of_trace real h.rays.1 h.rays.2 h.rays.star.1 h.rays.star.2 h.shell⟩ h.rays.star.1 eA eB
    fun ω k => dec ω fun σ c => k σ fun f e => c f (.inl e), ← sum, ← neg_add_cancel (S.cl (top S U <| S.l ·))]
  let π := res (inf_le_left : S.Δ ⊓ top S U ≤ _)
  have high {q : I × P → Prop} (k : ∀ᶠ x in S.filter, S.l x.1 * S.z x.2 < U x.2 → q x) : ∀ᶠ x in (S.restrict (S.Δ ⊓ top S U)).filter, q x :=
    eventually_res inf_le_left (k.mono fun x k p => k (by simpa [top, level] using (lt_min_iff.1 p).2))
  have gone {f : I → P → ℝ} (m : (fun i p => exp (f i p)) ∈ S.reals) (k : ∀ᶠ x in S.filter, 0 < S.z x.2 → S.l x.1 < U x.2 / S.z x.2 → f x.1 x.2 ≤ 2 - S.l x.1) : π.C (ex S f) = 0 :=
    (π.co (coords_real m)).trans <| (re_eq (S := S.restrict (S.Δ ⊓ top S U)) m (zero_mem _) (exp 2) (high (k.mono fun x k lt z => by
      simpa [← Real.exp_add, sub_eq_add_neg] using k z ((lt_div_iff₀ z).2 lt)))).trans (map_zero _)
  refine Monad.chern_add_add π.C π.A π.a (fun _ => cl_mul_of_res h.top_mem le_sup_right) (Matrix.ext fun i j => (map_mul ..).trans (mul_eq_zero_of_left
    (gone e₁ (.of_forall fun x z lt => by dsimp; grw [← le_soft, per_clampConstBetweenLevels z]; clear * - lt; grind)) _))
    (by rw [eB, right, map_sub, map_one, gone ew (bound.mono fun x b z lt => by have := b z; rw [per_clampToLevel z]; clear * - this lt; grind), sub_zero]) ?_
  rw [← sub_eq_zero, ← map_sub, ← diff, sub_zero, eξ, h.flat, neg_add_eq_sub, ← map_sub, π.cl (sub_mem (moderate_const de) (moderate_const h.div))]
  refine cl_small (sub_mem (moderate_const de) (moderate_const h.div)) (small_of_exp one_pos 1 0 (high (soft.mono fun ⟨i, p⟩ e lt => ?_)))
  obtain z | z := (z_nonneg (S := S) p).eq_or_lt
  · simp only [← z, mul_zero] at lt; simp [← z, e, lt.le]
  simp only [Pi.sub_apply, e, z.ne', ite_false]
  rw [soft_neg, mul_add, mul_div_cancel₀ _ z.ne', add_sub_cancel_left, abs_of_nonneg (mul_nonneg z.le (soft_nonneg _))]
  grw [soft_le, ← ((lt_div_iff₀ z).2 lt).le]; simp [mul_comm]

set_option maxHeartbeats 400000 in
theorem near (flat : S.cl (B <| S.l ·) + η = 0) (le : Fintype.card ι ≤ j + 1)
    (ih : (res (inf_le_left : S.Δ ⊓ low S U B ≤ _)).A (coeff j (chern (S.greens.a 1) x η (mixed S.greens.a M' (N.submatrix some some)))) = 0) :
    coeff (j + 1) (chern (S.greens.a 1) ξ η (mixed S.greens.a M N)) = coeff (j + 1) (chern (S.greens.a 1) x 0 0) := by
  have sum := add_mem mB h.top_mem
  have gl : low S U B ∈ growing P := growing_sup (sub_mem (level_mem _) sum) (zero_mem _)
  obtain ⟨gv, -, -, av⟩ := clampToLevel_mem (S := S) sum
  have eq : S.cl (low S U B <| S.l ·) = S.cl (clampToLevel S (B + top S U) <| S.l ·) + η + -S.cl (top S U <| S.l ·) := by
    rw [eq_neg_of_add_eq_zero_right flat, add_assoc, ← neg_add, ← sub_eq_add_neg, ← sub_eq_zero, ← map_add, ← map_sub, ← map_sub]
    refine cl_small (moderate_comp (sub_mem gl (sub_mem gv sum)) S.l) (small_of_exp one_pos 0 0 ((bound.and (late 2)).mono fun ⟨i, p⟩ ⟨b, two⟩ => ?_))
    have pz := z_nonneg (S := S) p; replace two := mul_le_mul_of_nonneg_right two pz; have : B (S.l i) p ≤ 0 := neg _ _
    simp only [low, clampToLevel, top, level, Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply, Pi.zero_apply, zero_mul, mul_assoc] at b two ⊢; clear * - b two pz this; grind
  have off i p (z : 0 < S.z p) (ne : low S U B (S.l i) p ≠ 0) : per S (B + top S U) i p ≤ -4 * S.l i := (div_le_iff₀ z).2 (le_of_not_ge fun le => ne (max_eq_right (sub_nonpos.2 le)))
  obtain ⟨r, e⟩ := h.start mB neg bound last shell ⟨_, moderate_comp gl S.l, eq, off⟩
  have time c := reals_slow (slow_mul S.l c)
  have pl i := (S.l i).cast_nonneg (α := ℝ)
  have above i p (z : 0 < S.z p) : per S (clampConstBetweenLevels S U) i p - 2 * S.l i ≤ -S.l i := by have := pl i; rw [per_clampConstBetweenLevels z]; clear * - this; grind
  have below i p (z : 0 < S.z p) : -4 * S.l i ≤ per S (clampToLevel S (B + top S U)) i p := per_clampToLevel z i ▸ le_max_right ..
  replace off i p (z : 0 < S.z p) ne : per S (clampToLevel S (B + top S U)) i p ≤ -4 * S.l i := per_clampToLevel z i ▸ max_le (min_le_of_left_le (off i p z ne)) le_rfl
  rw [← av] at eq
  generalize per S (clampConstBetweenLevels S U) = u, per S (clampToLevel S (B + top S U)) = v, per S (clampToLevel S B) = w, -S.cl (top S U <| S.l ·) = n at r e above below off eq
  rw [e, r.slide h.holo (slow_mul _ 2) (fun _ => by dsimp; positivity) le]
  have shift (v : I → P → ℝ) (c : ℝ) : re S v = re S (fun i p => v i p + c * S.l i) + re S fun i _ => -(c * S.l i) := by rw [← map_add]; congr; ext; simp
  let n' := -(η + S.greens.a (re S fun i p => v i p + 2 * S.l i))
  have r' : Ready M' (N.submatrix some some) x η n' w (fun i p => u i p - 2 * S.l i) (fun i p => v i p + 2 * S.l i) (3 * S.l ·) := by
    obtain ⟨d, md, ed, -⟩ := r.α
    refine ⟨sub_mem r.hu (time 2), add_mem r.hv (time 2), r.hw, r.neg, fun i p => le_add_of_le_of_nonneg (r.le i p) (by positivity), r.log, r.left, r.right, by simpa only [sub_add_add_cancel] using r.shell,
      ⟨_, add_mem md (moderate_comp gl S.l), ?_, fun i p z _ => above i p z⟩, 0, zero_mem _, by rw [map_zero]; ring, by simp⟩
    rw [map_add, ed, eq, shift v 2, show (re S fun i p => u i p - 2 * S.l i) = _ from map_add (re S) u fun i _ => -(2 * S.l i), map_add, map_add]; ring
  let π := res (inf_le_left : S.Δ ⊓ low S U B ≤ _)
  obtain ⟨s₀, s₁⟩ := neutral_left r'.hu above
  have deep : ∀ᶠ x in (S.restrict (S.Δ ⊓ low S U B)).filter, 0 < S.z x.2 → v x.1 x.2 ≤ -4 * S.l x.1 := eventually_res inf_le_left (.of_forall fun x p z => off _ _ z (lt_min_iff.1 p).2.ne')
  obtain ⟨g₀, g₁⟩ := r'.neutral _ (deep.mono fun x k z => .inr (by linarith [k z, pl x.1]))
  have mg := reals_gain r'.hv r.hw r.neg r'.le
  replace g₀ : π.C (re S _) = 0 := (π.co (coords_real mg)).trans g₀
  replace g₁ : π.C (ex S fun i p => -gain (w i p) (v i p + 2 * S.l i)) = 1 := (π.co (coords_real (reals_exp (neg_mem mg) fun i p => neg_nonpos.2 (gain_nonneg (r'.le i p))))).trans g₁
  have zw : π.C (ex S w) = 0 := (π.co (coords_real (reals_exp r.hw r.neg))).trans <| (re_eq (S := S.restrict (S.Δ ⊓ low S U B)) (reals_exp (S := S) r.hw r.neg) (zero_mem _) 1
    (deep.mono fun x k z => by simp; linarith [k z, pl x.1, r.le x.1 x.2])).trans (map_zero _)
  have zt : π.C (M' * N.submatrix some some).trace = 0 := by
    obtain ⟨t, m, e, tiny⟩ := r.shell
    rw [← e, π.co m]; refine (co_eq_zero (S := S.restrict (S.Δ ⊓ low S U B)) m).2 ?_
    simpa using! tiny_near (S := S.restrict (S.Δ ⊓ low S U B)) (f := fun i p => exp (u i p + v i p)) (g := 0) (fun k => eventually_res inf_le_left ((tiny k).mono fun _ h _ => h)) 1 (deep.mono fun x k z => by simp; linarith [k z, pl x.1, above x.1 _ z])
  have star (f) : π.C (star f) = star (π.C f) := by
    obtain ⟨⟨f, m⟩, rfl⟩ := hom_surjective f
    rw [hom_eq, ← co_star m, π.co m, π.co (star_mem m)]; exact co_star (S := S.restrict _) m
  obtain ⟨m₁, m₂⟩ := map_mul_eq_zero π.C star real h.holo.1.1 h.holo.1.2 h.holo.1.star.1 h.holo.1.star.2 zt
  rw [show n + _ = n' + S.cl (low S U B <| S.l ·) by rw [eq, shift v 2, map_add]; ring, value, Monad.chern_add π.C π.A π.a (fun _ => cl_mul_of_res gl le_sup_right), map_add,
    mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, cl_mul_of_res gl le_sup_right, add_zero, ← value, r'.slide h.holo (slow_mul _ 3) (fun _ => by dsimp; positivity) le]
  · obtain ⟨s₀, s₁⟩ := neutral_left (u := fun i p => u i p - 2 * S.l i - 3 * S.l i) (sub_mem r'.hu (time 3)) fun i p z => by linarith [above i p z, pl i]
    have hv : (fun i p => v i p + 2 * S.l i + 3 * S.l i) ∈ S.reals := add_mem r'.hv (time 3)
    have le : w ≤ fun i p => v i p + 2 * S.l i + 3 * S.l i := fun i p => by linarith [r.le i p, pl i]
    have mg := reals_gain hv r.hw r.neg le
    have g₀ := re_eq mg hv 1 <| .of_forall fun ⟨i, p⟩ z => by
      have : gain (w i p) _ ≤ Step.soft _ := Real.exp_le_exp.1 ((exp_gain (le i p)).trans_le (.trans (by simp [Real.exp_nonneg]) (exp_soft (v i p + 2 * S.l i + 3 * S.l i)).ge))
      grw [abs_of_nonneg (sub_nonneg.2 (le_gain (r.neg i p) (le i p))), this, soft_neg, add_sub_cancel_left, soft_le, one_mul, Real.exp_le_exp]; linarith [below i p z]
    have g₁ : ex S (fun i p => -gain (w i p) (v i p + 2 * S.l i + 3 * S.l i)) = _ := re_eq (reals_exp (neg_mem mg) fun i p => neg_nonpos.2 (gain_nonneg (le i p))) (zero_mem _) 1 <|
      .of_forall fun ⟨i, p⟩ z => by simp; linarith [below i p z, le_gain (r.neg i p) (le i p)]
    rw [value, Step.left, s₀, map_zero, add_zero]; congr 1
    refine (congrArg (Monad.chern _ _ x · _) ?_).trans (Monad.chern_kernel ?_ ?_)
    · rw [Step.right, g₀]; simp only [n', shift (fun i p => v i p + 2 * S.l i) 3, map_add]; ring
    · simp only [state, s₁, one_smul, r.left]
    · simp only [state, g₁, map_zero, zero_smul]
  · change π.A _ = 0 at ih ⊢
    simpa only [map_coeff, mixed, state, Step.left, Step.right, s₀, s₁, one_smul, map_zero, add_zero, map_add, map_sum, map_mul, π.a, Matrix.smul_apply, smul_eq_mul, g₀, g₁, one_mul] using ih
  · simp only [state, s₁, one_smul, r.left, map_one]
  · simp only [state, Matrix.trace_smul, smul_eq_mul, map_mul, g₁, r.right, map_sub, map_one, zw, sub_zero, mul_one]
  · simp only [state, s₁, one_smul, ray_sq h.holo.1.1, r.left]
  · simp only [state, s₁, one_smul, Matrix.mul_smul]; exact Matrix.ext fun i j => (map_mul π.C _ _).trans (mul_eq_zero_of_right _ (congrFun₂ m₁ i j))
  · simp only [state, s₁, one_smul, Matrix.smul_mul]; exact Matrix.ext fun i j => (map_mul π.C _ _).trans (mul_eq_zero_of_right _ (congrFun₂ m₂ i j))

end

theorem far {y} (my : y ∈ moderate P S.l) (ey : S.cl y = η) (last : N none none = 0) (shell : (M' * N.submatrix some some).trace = 0) (le : Fintype.card ι ≤ j + 1)
    (ih : ∀ i ≥ j, coeff i (chern (S.greens.a 1) x η (mixed S.greens.a M' (N.submatrix some some))) = 0) : coeff (j + 1) (chern (S.greens.a 1) ξ η (mixed S.greens.a M N)) = 0 := by
  have mB := sub_mem (level_mem (S := S) (-4)) h.top_mem
  have pl i := (S.l i).cast_nonneg (α := ℝ)
  have const i p (z : 0 < S.z p) : per S (level S (-4) - top S U + top S U) i p = -4 * S.l i := by rw [sub_add_cancel]; exact mul_div_cancel_right₀ _ z.ne'
  have tiny {f : I → P → ℝ} (k : ∀ i p, 0 < S.z p → f i p ≤ -S.l i) : S.Tiny fun i p => (0 : I → P → ℂ) i p - exp (f i p) :=
    tiny_of_exp one_pos 1 0 (.of_forall fun x z => by simpa using k _ _ z)
  obtain ⟨r, e⟩ := h.start mB (sub_nonpos.2 (le_sup_of_le_right ((level_mono (by simp)).trans level_zero.le)))
    (.of_forall fun ⟨i, p⟩ => by have := z_nonneg (S := S) p; dsimp [top, level]; nlinarith [le_max_left (U p - 1 * S.l i * S.z p) 0, pl i])
    ⟨0, zero_mem _, by rw [last, map_zero], tiny fun i p z => by linarith [(per_top z i).symm.trans (const i p z), le_max_right (U p / S.z p - S.l i) 0, pl i]⟩
    ⟨0, zero_mem _, by rw [shell, map_zero], tiny fun i p z => by linarith [(per_top z i).symm.trans (const i p z), le_max_left (U p / S.z p - S.l i) 0, pl i]⟩
    ⟨_, add_mem (add_mem (moderate_comp (clampToLevel_mem (S := S) (add_mem mB h.top_mem)).1 S.l) my) (neg_mem (moderate_comp h.top_mem S.l)), by simp only [map_add, map_neg, ey], fun i p z _ => (const i p z).le⟩
  obtain ⟨s₀, s₁⟩ := neutral_left (u := fun i p => per S (clampConstBetweenLevels S U) i p - 2 * S.l i) (sub_mem r.hu (reals_slow (slow_mul _ 2))) fun i p z => by
    have := pl i; rw [per_clampConstBetweenLevels z]; clear * - this; grind
  have less i p := le_add_of_le_of_nonneg (r.le i p) (show (0 : ℝ) ≤ 2 * S.l i by positivity)
  obtain ⟨g₀, g₁⟩ := neutral (reals_gain (v := fun i p => _ + 2 * S.l i) (add_mem r.hv (reals_slow (slow_mul _ 2))) r.hw r.neg less) (fun i p => gain_nonneg (less i p)) 1 <| .of_forall fun ⟨i, p⟩ z =>
    ((gain_le (less i p)).trans (sub_le_self _ (exp_pos _).le)).trans (by have := pl i; rw [one_mul, Real.exp_le_exp, per_clampToLevel z, const i p z]; clear * - this; grind)
  obtain ⟨m₁, m₂⟩ := mul_eq_zero_of_trace real h.holo.1.1 h.holo.1.2 h.holo.1.star.1 h.holo.1.star.2 shell
  rw [e, r.slide h.holo (slow_mul _ 2) (fun _ => by dsimp; positivity) le]
  simp only [value, state, Step.left, Step.right, s₀, s₁, g₀, g₁, one_smul, map_zero, add_zero]
  rw [Monad.chern_split r.left (by simpa [Matrix.trace, last] using h.trace.2.1) (by simp only [ray_sq h.holo.1.1, r.left, one_smul]) m₁ m₂]
  simp [lin, add_mul, mul_assoc, ih]

end Split
end FormsAsCovers.Summit.Height.Step
