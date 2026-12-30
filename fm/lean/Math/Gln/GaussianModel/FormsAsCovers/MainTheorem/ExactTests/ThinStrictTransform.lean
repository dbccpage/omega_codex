import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.SmallWallWeight

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (wider)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} {κ : TheoryConstantsCost} {m q : ℕ} {z V W : P → ℝ} {C U U' : Y → ℝ} {T : Sheaves Y} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ} {a b e g a' b' e' g' : ℝ}

theorem eventually_scale {Φ : ℝ → Prop} (p : 0 < a) (h : ∀ᶠ θ in 𝓝[>] 0, Φ θ) : ∀ᶠ θ in 𝓝[>] 0, Φ (θ * a) :=
  (TendstoNhdsWithinIoi.mul_const p (tendsto_id (x := 𝓝[>] 0))).eventually (by rwa [zero_mul])

variable (T C U a b) in
def Slopes (f : T.Ob → ℝ) : Prop := ∀ᶠ θ in 𝓝[>] 0, ∀ M, T.LiesOn C M → |f M| ≤ a * T.mass M + b * Near.slope T θ M U

theorem Slopes.abs_le {f M} {K A r : ℝ} {k : ℕ} (h : Slopes C U T a b f) (quiet : HasBoundedSlopeImage T K) (concavity : -C ∈ T.Nef ∧ -C ⊔ 0 ∈ T.Nef) (pU : 0 ≤ U) (dom : T.Dom r U)
    (test : T.IsTest (fun _ => True) g f) (pa : 0 ≤ a) (pb : 0 ≤ b) (pA : 0 < A) (pk : 0 < k) (le : k * A * r ≤ 1) (on : T.LiesOn C M) :
    |f M| ≤ K * ((a + b / A) * T.mass M + g * (T.mass (T.cone (A • U) M) + T.mass M / k)) := by
  obtain ⟨n, h, pn⟩ := (((tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat A, (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩).eventually h).and
    (eventually_gt_atTop 0)).exists
  have := quiet (Z := (k * A) • U) (b := a + b / A) concavity (smul_nonneg (by positivity) pU) ((dom.smul (abs_of_nonneg (by positivity)).le).mono le) pk pn (by positivity) test
    (fun N on => (h N on).trans (by
      have := slope_nonneg (T := T) (δ := A / n) (M := N) (z := U); have := T.mass_nonneg N
      rw [smul_smul, show ((n * k : ℕ) : ℝ)⁻¹ * (k * A) = A / n by push_cast; field_simp, mass_cone_eq (by positivity), mul_add]
      exact add_le_add (by gcongr; exact le_add_of_nonneg_right (by positivity)) (by grw [← pa, zero_add]; apply le_of_eq; field_simp))) on
  rwa [smul_smul, inv_mul_cancel_left₀ (by positivity)] at this

variable (T C U a b e) in
def Leans (θ : Tests.Poly Y) : Prop := ∃ μ, NormLocal T C (θ - μ) a e ∧ NormOn T (fun _ => True) μ b ∧
  ∀ᶠ θ in 𝓝[>] 0, ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op μ χ M| ≤ b * Near.slope T θ M U

theorem Leans.single {θ χ} (t : T.IsTest (fun _ => True) 1 χ) : Leans C U T a b e θ → Slopes C U T (a + e) b (T.op θ χ)
  | ⟨μ, x, _, y⟩ => y.mono fun _ y M on => by grw [← sub_add_cancel θ μ, map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, x t (t.mono (by simp)) on, y χ M t, mul_one, mul_one]

theorem Leans.square {θ θ' χ n K} (h : Leans C U T a b e θ) (k : Leans C U' T a' b' e' θ') (rules : Rules T n K) (u : T.Eff U) (u' : T.Eff U') (N : NormOn T (fun _ => True) θ g)
    (N' : NormOn T (fun _ => True) θ' g') (pb : 0 ≤ b) (pb' : 0 ≤ b') (pg : 0 < g) (pg' : 0 < g') (pa : 0 ≤ a' + e') (t : T.IsTest (fun _ => True) 1 χ) :
    Slopes C (U + U') T (a * (a' + e') + e * (g' + b')) (2 * (1 + T.cost 1) * (b * g' + b' * (g + b))) (T.op (θ * θ') χ) := by
  obtain ⟨⟨μ, x, y, z⟩, μ', x', y', z'⟩ := And.intro h k
  have test {θ g} (h : NormOn T (fun _ => True) θ g) (p : 0 < g) : T.IsTest (fun _ => True) g (T.op θ χ) := ⟨thick_top.additive_op t.1 θ, p.le, fun m => mul_one g ▸ h t m⟩
  have one := test (normOn_sub N y zero_le_one) (by positivity); have two := test (normOn_sub N' y' zero_le_one) (by positivity)
  rw [one_smul, one_mul] at one two
  obtain ⟨R, pR, dom, dom'⟩ := ((eventually_gt_atTop 0).and ((Sheaves.eventually_dom u.1).and (Sheaves.eventually_dom u'.1))).exists
  filter_upwards [eventually_scale one_half_pos z, eventually_scale one_half_pos z', Ioc_mem_nhdsGT (inv_pos.2 pR)] with δ z z' ⟨pδ, small⟩ M on
  have slope {v μ b c ψ} (eff : T.Eff v) (dom : T.Dom R v) (le : v ≤ U + U') (pb : 0 ≤ b) (p : 0 < c) (t : T.IsTest (fun _ => True) c ψ)
      (h : ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op μ χ M| ≤ b * Near.slope T (δ * (1 / 2)) M v) : |T.op μ ψ M| ≤ c * (b * (2 * (1 + T.cost 1) * Near.slope T δ M (U + U'))) := by
    have := h _ M ((t.smul c⁻¹).of_le (by simp [abs_of_pos p, p.ne']))
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀ p] at this
    have d := (dom.smul (show |δ * (1 / 2)| ≤ R⁻¹ by rw [abs_of_pos (by positivity)]; linarith)).mono (inv_mul_le_one (a := R))
    grw [this, Near.slope, rules.mass_cone (eff_smul eff (by positivity)) (eff_smul ⟨add_mem u.1 u'.1, add_nonneg u.2 u'.2⟩ pδ.le) (fun p => by have := le p; dsimp at this ⊢; nlinarith),
      T.mass_twist le_rfl d.neg.1 d.neg.2 rfl, mass_cone_eq pδ, abs_of_pos (by positivity)]; apply le_of_eq; field_simp
  rw [show θ * θ' = (θ - μ) * (θ' - μ') + (μ * θ' + μ' * (θ - μ)) by ring, map_add, map_add, map_mul, map_mul, map_mul]
  exact (norm_add_le_of_le (E := ℝ) (x two ⟨two.1.mono (by simp), pa, fun on => by simpa only [mul_one] using x' t (t.mono (by simp)) on⟩ on)
    (norm_add_le_of_le (E := ℝ) (slope u dom (le_add_of_nonneg_right u'.2) pb pg' (test N' pg') z) (slope u' dom' (le_add_of_nonneg_left u.2) pb' (by positivity) one z'))).trans_eq (by ring)

variable [Divisors P] {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}

set_option maxHeartbeats 800000 in
theorem Stock.long (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (tame : coord ⊔ 0 ∈ F.Tame)
    (square : (whole _).Dominates Z' (point (V ∘ down) coord * (point (V ∘ down) coord / (W ∘ down ⊔ 0)))) :
    ∃ B, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ k > (0 : ℕ), ∃ (l : ℕ) (b : ℝ), ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ C : Y → ℝ, IsConvex (-C) →
    (∀ y, 0 < C y → C y ≤ V (σ y).1 - k * (σ y).2 ∧ C y ≤ V (σ y).1 - l * z (σ y).1) → ∀ᶠ T in (whole Y).rich, Fit κ T → R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef →
      R • T.H - (Z' ∘ Inert.of) ∘ Exact.thin (k : ℝ)⁻¹ ∘ σ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • (Z' ∘ Inert.of) ∘ σ ∈ T.Nef → ∀ t > 0, T.Dom t (Near.Line.pt ∘ σ) → ∀ᶠ j in atTop, ∃ μ,
        NormLocal T C (rename (· ∘ σ) (ζ.line V j) - μ) (B * R ^ (m + 1 + 1) * t) (ε / N) ∧ Near.NormOn T (fun _ => True) μ (b / N) ∧
        ∀ᶠ θ in nhdsWithin 0 (.Ioi 0), ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op μ χ M| ≤ b / N * Near.slope T θ M (Near.Line.pt ∘ σ) := by
  obtain ⟨⟨_, pt⟩, ⟨_, built⟩, S, pS, total⟩ := And.intro h.pointwise (And.intro h.built (h.sound.exists_sum q))
  obtain ⟨⟨S', pS', multiple⟩, B, pB, steps⟩ := And.intro (exists_multiple h.sound pt built) built
  have := κ.one_le; have := local_to_sheaf_const_pos F; have dD := Setup.tame_div h.sound.tame; have dV := pulls_down.div (div_of_concave h.frames.concave)
  have dυ := Space.mem_div (Y := whole _) (IsConvex.of_unit (unit_coord (P := P)))
  have sum I {a : ℝ} (p : 0 ≤ a) : ∑ i ∈ range I, |π.c i| * ((i + 2) ^ q * a) ≤ S * a := by simp only [← mul_assoc]; grw [← sum_mul, total]
  have pow (i : ℕ) : (1 : ℝ) ≤ (i + 2) ^ q := one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
  refine ⟨(2 ^ κ.C) ^ 2 * (2 ^ κ.C * κ.K) ^ 2 * (S + (B + S' + 1)) * fee F, fun R one ε pε => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (R ^ (m + 1 + 1) * (2 ^ κ.C) ^ 2 * (2 ^ κ.C * κ.K) ^ 2 * (6 * S + 3))
  obtain ⟨I, tail⟩ := (h.tail η pη).exists
  choose μ mem zero b pb firstSubRampRatio using fun i => (h.good i).exists_firstSubRampRatio (h.fine i) dD le_sup_right h.frames.half (Setup.tame_div tame) fun _ => max_le_max_right 0 (min_le_left ..)
  obtain ⟨⟨tiny, b₁, p₁, slope⟩, b₂, norm⟩ := Submodule.sum_mem _ (t := range I) fun i _ => Submodule.smul_mem _ (π.c i) (mem i)
  obtain ⟨k, two, deep, less⟩ := ((eventually_ge_atTop 2).and (((tendsto_const_div_atTop_nhds_zero_nat B).eventually_lt_const (half_pos pη)).and
    ((range I).eventually_all.2 fun i _ => (tendsto_const_div_atTop_nhds_zero_nat (b i)).eventually_le_const pη))).exists
  refine ⟨k, by omega, k, R ^ (m + 1 + 1) * max b₁ b₂, fun Y _ σ s C concavity on => ?_⟩
  have strict y p := (on y p).1
  have amid y (p : 0 < C y) : (σ y).2 + z (σ y).1 < V (σ y).1 ∧ k * z (σ y).1 < V (σ y).1 := by
    obtain ⟨⟨a, b⟩, -, c⟩ := And.intro (on y p) (h.inside p (on y p).2)
    exact ⟨by nlinarith [show (2 : ℝ) ≤ k from mod_cast two], by linarith⟩
  have top (n : ℕ) := (multiple (η / (n + 1) / 2) (by positivity)).choose_spec n
  replace top (n : ℕ) := eventually_fitted_eventually_atTop <| ((top n).and ((eventually_ge_atTop n).and (eventually_ge_atTop (multiple (η / (n + 1) / 2) (by positivity)).choose))).mono fun j late =>
    h.frames.torsion s (𝒬 := {0}) (Ω := {x | x.2 + z x.1 < V x.1 ∧ k * z x.1 < V x.1}) (a := η / (n + 1)) (b := B + S' + 1) Z n (h.mem j) tame (by positivity) (by positivity) concavity amid fun U fin on => by
      obtain ⟨i, le, level⟩ := (h.frames.data h.sound).level_of (l := k) h.frames.top fin (on.mono fun x p => sub_pos.2 (h.frames.deep p.2))
      have eq : Setup.cls _ _ (X (point (V ∘ down) coord)) = Setup.cls _ _ (X (coord ⊔ 0)) := Near.Arch.cls_congr (F := True.long n (wider F) Z) (l := F.near F.z U) ((True.near_of (F := F) (sub_mem dV dυ)
        (on.mono fun x p => h.frames.fibre ▸ le_sub_iff_add_le'.2 p.1.le)).mono fun x p => congrArg (max · 0) (min_eq_left (sub_pos.1 p).le))
        (True.tame_long h.sound.tame) (True.tame_long (F := wider F) tame)
      suffices ∃ Q ∈ F.polys, ‖(wider F).cls (F.near F.z U) Q‖ ≤ B + S' ∧
          ‖(True.long n (wider F) Z).cls (F.near F.z U) ((ζ.pull down).poly (point (V ∘ down) coord) j - X (point (V ∘ down) coord) * Q)‖ < η / (n + 1) from
        this.imp fun Q k => ⟨k.1, k.2.1.trans_lt (lt_add_one _), 0, rfl, zero_mem _, by simpa only [sub_zero, map_sub, map_mul, eq] using k.2.2⟩
      obtain ⟨L, jL, ξ, -, e, -, -, step, -⟩ := steps j
      obtain shallow | far := le_or_gt i L
      · refine (step.rest n U shallow level).imp fun Q x => ⟨x.1, le_add_of_le_of_nonneg x.2.1 pS', (e ▸ x.2.2).trans_lt ?_⟩
        grw [← show k ≤ i from le, ← le_add_of_nonneg_right (a := (k : ℝ)) zero_le_two, ← late.2.1.trans jL, ← one_le_two]
        exact (mul_lt_mul_of_pos_right deep (by positivity)).trans_eq (by ring)
      exact (late.1 U i (late.2.2.trans (jL.trans far.le)) fin level).imp fun Q x => ⟨x.1, le_add_of_nonneg_of_le pB.le x.2.1, x.2.2.trans_lt (half_lt_self (by positivity))⟩
  have scale := Pulls.of.comp ((pulls_thin (P := P) (k : ℝ)⁻¹).comp .out)
  have dG : V ∘ down - (k : ℝ) • coord ∈ (whole _).Div := by divisor
  replace firstSubRampRatio i := firstSubRampRatio i (δ := (k : ℝ)⁻¹) (by positivity) dG (scale.dominates (h.frames.dom (point (V ∘ down) coord) (by simp))) (scale.dominates square)
    (fun p => (abs_of_nonneg (le_max_right ..)).trans_le ((le_mul_of_one_le_left (le_max_right ..) one_le_two).trans (h.frames.half (.of (Exact.thin _ p.out)))))
    fun p (q : 0 < V (down p) - k * coord p) => by
      show max (min (coord p) (V (down p))) 0 = _ * max (min ((k : ℝ)⁻¹⁻¹ * coord p) (V (down p))) 0
      rw [inv_inv, min_eq_left (sub_pos.1 q).le, mul_max_of_nonneg _ _ (by positivity), inv_mul_cancel_left₀ (by positivity), mul_zero]
      obtain n | n := le_total (coord p) 0
      · simp [n]
      rw [min_eq_left (by nlinarith [show (2 : ℝ) ≤ k from mod_cast two])]
  filter_upwards [fitted_iff.1 ((h.frames.above s).and <| (eventually_countable_forall.2 top).and <| (h.frames.late h.sound s ((tiny η pη).and (slope.and norm))).and <|
    (h.frames.unit s (tail.and (F.rich (eventually_countable_forall.2 fun l : ℕ => Space.eventually_inf dG (h.sound.band.deep l))))).and <| (range I).eventually_all.2 fun i _ =>
      (h.frames.patch h.sound s pt (h.good i) (h.fine i) concavity).and (h.frames.late h.sound s ((firstSubRampRatio i).and (((mem i).1.1 η pη).and ((h.frames.data h.sound).rich
        (eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun n => eventually_all.2 (zero i l n))))))), h.op_line s, h.cut s concavity fun y p => (h.inside p (on y p).2).1,
    h.main s s rfl (div_of_concave concavity) fun y p => (le_add_of_nonneg_right (h.frames.nonneg _)).trans_lt (amid y p).1, s.long F h.frames.dim h.frames.div h.frames.dom F.fits]
    with T all eq cut main long fit nef thin N big base t pt dom
  obtain ⟨above, top, mild, ⟨⟨tail, inf⟩, -⟩, each⟩ := all fit R one nef
  obtain ⟨-, long⟩ := long fit R one above N big base
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' ((Nat.one_le_floor_iff N).2 big)
  have lo := Nat.floor_le (zero_le_one.trans big); have hi := Nat.lt_floor_add_one N; have pR := inv_pos.2 (one_pos.trans_le one); have lim := tendsto_atTop_mono h.late tendsto_id
  rw [e, Nat.cast_succ] at lo hi
  filter_upwards [top n, tail _ long, lim.eventually (mild long), lim.eventually ((range I).eventually_all.2 fun i m =>
    ((tendsto_add_atTop_nat 1).eventually ((each i m).1 (η * N⁻¹) (by positivity))).and ((each i m).2 long))] with j top tail ⟨tiny, slope, norm⟩ each
  have back θ χ M : T.op (R ^ (m + 1 + 1) • rename (Push.inert T σ pR).map θ) χ M = R ^ (m + 1 + 1) * (Push.inert T σ pR).sheaves.op θ χ M := by rw [map_smul, ← Push.op_eq]; rfl
  refine ⟨R ^ (m + 1 + 1) • rename (Push.inert T σ pR).map ((∑ i ∈ range I, π.c i • μ i) (l j)), normLocal_of_one (fun {c χ M} test near lies => ?_) (by positivity),
    normOn_of_one fun χ test M _ => ?_, ((eventually_scale (inv_pos.1 pR) slope).and self_mem_nhdsWithin).mono fun θ x χ M test => ?_⟩
  pick_goal 2
  · have x : _ ≤ b₂ * N⁻¹ * 1 * T.mass M := norm (Push.isTest.2 test) trivial
    have := T.mass_nonneg M
    grw [back, abs_mul, abs_of_pos (by positivity), x, ← le_max_right]; apply le_of_eq; ring
  pick_goal 2
  · have y : _ ≤ b₁ * (N⁻¹ * (T.mass (T.cone (R⁻¹ • (θ * R) • Line.pt ∘ σ) M) / |θ * R|)) := x.1 χ (Push.isTest.2 test) M
    have pθ : 0 < θ := x.2; have := T.mass_nonneg (T.cone (θ • Line.pt ∘ σ) M)
    rw [smul_smul, mul_comm θ, inv_mul_cancel_left₀ (by positivity)] at y
    grw [back, abs_mul, abs_of_pos (by positivity), y, Near.slope, ← le_max_left, ← show |θ| ≤ |R * θ| by gcongr; exact le_mul_of_one_le_left pθ.le one]; apply le_of_eq; ring
  have := near.nonneg; have := T.mass_nonneg M
  replace main (i : ℕ) ne L on : _ ≤ (i + 2) ^ q * (t * fee F * c) * T.mass L := (main i fit one R one above t pt dom test near ne L on).trans (by
    have := T.mass_nonneg L; grw [pow_le_pow_right₀ one (m + 1).le_succ]; apply le_of_eq; field_simp)
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, eq j one M test, back, ← mul_sub, ← Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub, abs_mul, abs_of_pos (by positivity)]
  grw [← small, cut (l j + 1) one (a := (S + (B + S' + 1)) * (t * fee F * c) + (6 * S + 3) * (η * N⁻¹)) fit (by positivity) test (fun L on z => ?_) (fun L on deep => ?_) lies]
  · apply le_of_eq; ring
  all_goals have := T.mass_nonneg L
  · have x := top N lo (by simpa only [smul_sub, smul_inv_smul₀ (one_pos.trans_le big).ne'] using PointedCone.smul_mem _ (zero_le_one.trans big) (long.base ()).2) t pt
      (Push.dom.2 ((dom.smul ((abs_of_pos pR).trans_le (inv_le_one_of_one_le₀ one))).mono (one_mul t).le)) test (c := min c 1)
      (min_rec' (T.IsTest (T.LiesOn C) · χ) near (test.mono (by simp))) le_rfl (by simp) on z
    have y : _ ≤ η * (N⁻¹ * T.mass L) := tiny χ (Push.isTest.2 test) L z
    rw [map_sub]
    refine (norm_sub_le_of_le (E := ℝ) x (y.trans (le_mul_of_one_le_left (by positivity) κ.one_le))).trans ?_
    nth_grw 1 [add_mul _ _ (min c 1), min_le_right, min_le_left, ← show N / 2 ≤ n + 1 by linarith [n.cast_nonneg (α := ℝ)], div_div_eq_mul_div]
    rw [← sub_nonneg]; ring_nf; positivity
  have first := (abs_op_sum (T := (Push.inert T σ pR).sheaves) (θ := fun i => π.cycle (point (V ∘ down) coord) i - μ i (l j)) (χ := χ) (M := L) fun i m ne =>
    have ⟨patch, _⟩ := each i m
    (patch (a := (i + 2) ^ q * (t * fee F * c) + η * N⁻¹) test (by positivity)
      (fun L on => (main i ne L on).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (T.mass_nonneg L)))
      (fun L z => ((each i m).2.2.1 χ (Push.isTest.2 test) L z).trans_eq (mul_assoc ..).symm) (fun n c L => (each i m).2.2.2 _ n c (Push.isTest.2 test))
      (fun L lies deep edge => ((each i m).2.1 (by
        show (Push.inert T σ pR).map _ ∈ T.Nef
        rw [map_sub, Push.map_H]; simpa only [smul_sub, inv_smul_smul₀ (inv_pos.1 pR).ne'] using! T.Nef.smul_mem pR.le thin) (Push.isTest.2 test) edge
        (inf _ L (Push.liesOn_comp ▸ lies.mono strict) deep)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity)
          (by grw [inv_mul_eq_div, less i m])) (T.mass_nonneg L))) L on deep).trans
      (by nth_grw 1 2 [le_mul_of_one_le_left pη.le (pow i)]; apply le_of_eq; ring)).trans
    (sum I (a := (2 ^ κ.C * κ.K) ^ 2 * (t * fee F * c + 6 * (η * N⁻¹)) * T.mass L) (by positivity))
  have rest : _ ≤ η * N⁻¹ * 1 * T.mass L := tail (Push.isTest.2 test) (deep.mono fun p _ => sub_le_sub_left (mul_le_mul_of_nonneg_right (by simp) (F.nonneg p)) _)
  rw [← sub_add_sub_cancel _ (π.upto (point (V ∘ down) coord) I), map_add, show π.upto _ I - _ = ∑ i ∈ range I, π.c i • (π.cycle (point (V ∘ down) coord) i - μ i (l j)) by
    simp [Patches.upto, smul_sub]]
  refine (norm_add_le_of_le (E := ℝ) (rest.trans (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (n := 2) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := κ.C) one_le_two) κ.one_le)))) first).trans ?_
  rw [← sub_nonneg]; ring_nf; positivity

theorem Class.IsLean.mono {H H' Z Z' : P × ℝ → ℝ} (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) (h : ζ.IsLean z V H Z κ m) : ζ.IsLean z V H' Z' κ m := by
  have sum : IsConvex (H' + Z' - (H + Z)) := (x.add y).congr fun _ => by dsimp; ring
  refine ⟨?_, fun δ i R one ε p Y _ σ s => ?_, ?_,
    h.4.imp fun _ h ε p => (h ε p).imp fun _ h Y _ σ s => ((h Y σ s).and (s.above sum y)).mono fun _ h fit R one u => h.1 fit R one (h.2.1 u)⟩
  · refine h.1.imp fun _ h R one ε p => (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h Y _ σ s C concavity on => ?_
    filter_upwards [h Y σ s C concavity on, s.above sum y, ((Pulls.fst.comp s).line (zero_mem _)).above x y] with T h a b fit u d R one v using h fit (a.1 u) d R one (b.1 v)
  · filter_upwards [h.2 δ i R one ε p Y σ s, s.above sum y, ((pulls_thin δ).comp s).above sum y] with T h a b fit u v using h fit (a.1 u) (b.1 v)
  refine h.3.imp fun _ h R one ε p => (h R one ε p).imp fun k => .imp_right <| .imp fun _ => .imp fun _ h Y _ σ s C concavity on => ?_
  filter_upwards [h Y σ s C concavity on, s.above sum y, ((pulls_thin (k : ℝ)⁻¹).comp s).above y y] with T h a b fit u v N big w using h fit (a.1 u) (b.1 v) N big (a.2 big w)

end FormsAsCovers.Summit.Exact
