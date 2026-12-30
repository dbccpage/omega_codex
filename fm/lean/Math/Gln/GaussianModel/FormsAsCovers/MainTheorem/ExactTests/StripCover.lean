import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Existence

namespace FormsAsCovers.Summit.Exact
open Grand NumberField Filter FormsAsCovers.Infinity FormsAsCovers.Infinity.Pole Set
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss IsChains)
open FormsAsCovers.Infinity.True (IsBasic IsFamily)
open Real (exp)
variable {P : Type} [Divisors P] {n N o : ℕ} {V : P → ℝ}

section
variable {κ κ' : TheoryConstantsCost} {ζ : Class P} {z Q : P → ℝ} {H Z : P × ℝ → ℝ} {m : ℕ} (le : κ ≤ κ')
include le

theorem eventually_lower {Φ : Tests.Sheaves P → Prop} (h : ∀ᶠ T in (Near.Copy.whole P).rich, Fit κ' T → Φ T) : ∀ᶠ T in (Near.Copy.whole P).rich, ∀ f : Fit κ T, Φ (raise T (f.le le)) :=
  let ⟨_, sub, count, k⟩ := Tests.Space.exists_countable_of_eventually_rich h
  ((eventually_countable_ball count).2 fun _ m => Tests.Space.eventually_nef (sub m)).mono fun T rich f => k (raise T (f.le le)) rich (f.raise le)

theorem IsSlim.lower {Ω θ a b} (h : IsSlim Q Ω θ H Z κ' m a b) : IsSlim Q Ω θ H Z κ m a b := fun Y _ σ s C concavity on =>
  (eventually_lower le (h Y σ s C concavity on)).mono fun _ h f R a b N c d ε p => (h f R a b N c d ε p).mono fun _ h _ _ _ t n =>
    funext (op_raise (f.le le) t _) ▸ (isTest_raise (l := f.le le)).1 (h (isTest_raise.2 t) (isTest_raise.2 n))

theorem Class.IsDeep.lower {t} (h : ζ.IsDeep z V t H Z κ' m) : ζ.IsDeep z V t H Z κ m :=
  ⟨h.1.imp fun _ h l deep R one => let ⟨θ, p, A, N, h⟩ := h l deep R one
    ⟨θ, p, A, N, fun Y _ σ s => (eventually_lower le (h Y σ s)).mono fun _ h f a N b c => (h f a N b c).mono fun _ h χ t M on => op_raise (f.le le) t _ M ▸ h χ (isTest_raise.2 t) M on⟩,
    h.2.imp fun _ h Q low l => (h Q low l).lower le, fun ε p => (h.3 ε p).mono fun _ => .imp fun _ h Q low => (h Q low).lower le⟩

theorem IsSteady.lower [HasField n] {pr : P → Pair n} {Ω θ} (h : IsSteady pr Q Ω θ H κ' m) : IsSteady pr Q Ω θ H κ m := fun ε p => (h ε p).mono fun _ h g Y _ ρ σ r s e C concavity on =>
  (eventually_lower le (h g Y ρ σ r s e C concavity on)).mono fun _ h f R a b c => (h f R a b c).mono fun _ h _ _ _ t n =>
    funext (op_raise (f.le le) t _) ▸ (isTest_raise (l := f.le le)).1 (h (isTest_raise.2 t) (isTest_raise.2 n))

theorem Class.IsLean.lower (h : ζ.IsLean z V H Z κ' m) : ζ.IsLean z V H Z κ m := by
  have near {Y} {T : Tests.Sheaves Y} {C θ a b} (f : Fit κ T) (h : NormLocal (raise T (f.le le)) C θ a b) : NormLocal T C θ a b := fun _ _ _ M t n on =>
    op_raise (f.le le) t _ M ▸ h (isTest_raise.2 t) (isTest_raise.2 n) on
  have norm {Y} {T : Tests.Sheaves Y} {S θ a} (f : Fit κ T) (h : Near.NormOn (raise T (f.le le)) S θ a) : Near.NormOn T S θ a := fun _ _ t M on =>
    op_raise (f.le le) t _ M ▸ h (isTest_raise.2 t) on
  exact ⟨h.1.imp fun _ h R one ε p => (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h Y _ σ s C concavity on =>
      (eventually_lower le (h Y σ s C concavity on)).mono fun _ h f a b R c d t e g => (h f a b R c d t e g).mono fun _ => near f,
    fun δ i R one ε p Y _ σ s => (eventually_lower le (h.2 δ i R one ε p Y σ s)).mono fun _ h f a b => (h f a b).mono fun _ => norm f,
    h.3.imp fun _ h R one ε p => (h R one ε p).imp fun _ => .imp_right <| .imp fun _ => .imp fun _ h Y _ σ s C concavity on =>
      (eventually_lower le (h Y σ s C concavity on)).mono fun _ h f a b N c d t e g => (h f a b N c d t e g).mono fun _ => .imp fun _ h =>
        ⟨near f h.1, norm f h.2.1, h.2.2.mono fun _ h χ M t => op_raise (f.le le) t _ M ▸ h χ M (isTest_raise.2 t)⟩,
    h.4.imp fun _ h ε p => (h ε p).imp fun _ h Y _ σ s => (eventually_lower le (h Y σ s)).mono fun _ h f R a b => (h f R a b).imp (norm f) (·.mono fun _ => norm f)⟩

noncomputable def Class.Purity.lower (h : ζ.Purity z V H Z κ' m) : ζ.Purity z V H Z κ m :=
  { h with
    norm := by
      obtain ⟨B, pB, k⟩ := h.norm
      refine ⟨B, pB, fun Y _ σ s => ?_⟩
      filter_upwards [eventually_lower le (k Y σ s)] with T k f R a b j _ _ t M _
      exact op_raise (f.le le) t _ M ▸ k f R a b j (isTest_raise.2 t) trivial
    lean := h.lean.imp fun _ => .imp_right fun h l Y _ σ s C concavity on => (eventually_lower le (h l Y σ s C concavity on)).mono fun _ h f R a n b c R₀ d e t p dom ε q =>
      (h f R a n b c R₀ d e t p dom ε q).mono fun _ h _ _ _ M x y u => op_raise (f.le le) x _ M ▸ h (isTest_raise.2 x) (isTest_raise.2 y) u }

theorem Class.IsPureLow.lower {Z₀} (h : ζ.IsPureLow z V H Z Z₀ κ' m) : ζ.IsPureLow z V H Z Z₀ κ m := h.imp fun _ => .imp_right fun h l Y _ σ s C concavity on =>
  (eventually_lower le (h l Y σ s C concavity on)).mono fun _ h f R a n b c R₀ d e t p dom ε q => (h f R a n b c R₀ d e t p dom ε q).mono fun _ h _ _ _ M x y u v =>
    op_raise (f.le le) x _ M ▸ h (isTest_raise.2 x) (isTest_raise.2 y) u v

theorem Class.IsCauchy.lower (h : ζ.IsCauchy V H Z κ' m) : ζ.IsCauchy V H Z κ m := fun ε p => (h ε p).imp fun _ h Y _ σ s =>
  (eventually_lower le (h Y σ s)).mono fun _ h f R a b i c j d _ _ t M on => by exact op_raise (f.le le) t _ M ▸ h f R a b i c j d (isTest_raise.2 t) on

theorem Class.HasSmallDefect.lower [HasField n] {pr : P → Pair n} (h : ζ.HasSmallDefect pr V H Z κ') : ζ.HasSmallDefect pr V H Z κ := fun R one ε p =>
  (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h => h.mono fun _ h => h.mono fun _ h i Y _ ρ σ e => (eventually_lower le (h i Y ρ σ e)).mono fun _ h f N a b c =>
    (h f N a b c).mono fun _ h χ M t => op_raise (f.le le) t _ M ▸ h χ M (isTest_raise.2 t)

theorem Class.IsSlow.lower [HasField n] {pr : P → Pair n} {u} (h : ζ.IsSlow pr z u V H Z κ') : ζ.IsSlow pr z u V H Z κ := fun R one ε p =>
  (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h => h.mono fun _ h i => (h i).mono fun _ h Y _ ρ σ r s e => (eventually_lower le (h Y ρ σ r s e)).mono fun _ h f N a b c =>
    (h f N a b c).mono fun _ h _ _ t M on => op_raise (f.le le) t _ M ▸ h (isTest_raise.2 t) on

theorem Class.HasGraphs.lower [HasField n] {pr : P → Pair n} {g} : ζ.HasGraphs pr z V g H Z κ' m → ζ.HasGraphs pr z V g H Z κ m :=
  .imp fun _ => .imp_right fun h β i => (h β i).imp fun _ h Q low w p l s => (h Q low w p l s).imp (·.lower le) (.imp (·.lower le) (.imp (·.lower le) (.imp (·.lower le)
    fun h ε p => (h ε p).mono fun _ => (·.lower le))))

end

variable (n) in
theorem exists_anomaly : ∃ f, ∀ c : Chain n, max (c.G f) 0 = c.z := ⟨-(Real.log 2)⁻¹ • _, fun c => .symm <| by
  rw [Chain.z, Chain.anomaly, div_eq_inv_mul, mul_max_of_nonneg _ _ (by positivity), mul_zero, map_smul, smul_eq_mul, neg_mul, mul_neg]⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Pair n}

theorem exists_unit (h : IsFamily pr) : ∃ a ∈ units P, a ⊔ 0 = fun p => (pr p).chain.z := let ⟨f, e⟩ := exists_anomaly n; ⟨_, h.chains.unit f, funext fun _ => e _⟩

variable [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K' : Patch.Complexify (Graph.base n) 1} (rot : K'.rot = Graph.GraphBandOrders.acting (Graph.base n) i)
  {ε : ℝ} {ψ : ℝ → ℝ} {A : TubeFamily N pr ε} (band : A.IsBand o ψ V) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1)
include hi two rot band near one

theorem TubeFamily.IsBand.graph_mem {p} (z : 0 < (pr p).chain.z) (deep : (pr p).chain.z < V p) :
    0 < (pr p).det.mirror.z ∧ (pr p).det.mirror.z ≤ 4 * (pr p).det.z ∧ ‖graphOf K' (pr p).det‖ ∈ Icc 4⁻¹ 4 := by
  have z' := (pr p).chain.mirror.z_nonneg.lt_of_ne' fun e => z.ne' ((band.legs p (z.trans deep)).2 e)
  have quat := (isQuaternion_det hi two z z').1
  rw [← (legs_det _).1] at z deep; rw [← (legs_det _).2] at z'
  obtain ⟨M, -, order⟩ := band.strict.order
  have low : 8 * (pr p).det.z < depth (pr p).det * ψ (spot (pr p).det) := by
    have := (abs_le.1 ((order p).2 quat)).2
    dsimp at this; linarith [(pr p).det.fibreWeight_nonneg N, (pr p).det.fibreWeight_nonneg A.d, mul_nonneg A.nonneg z.le]
  have small := abs_le.1 (near _ (right_ne_zero_of_mul (low.trans' (by positivity)).ne'))
  replace low := low.trans_le (mul_le_of_le_one_right (depth_nonneg _) (one _))
  obtain ⟨b', q, hb', r'⟩ := Phase.base_points hi two rot _ (pr p).det_fixed z z'
  generalize (pr p).det = c at *
  obtain ⟨_, b, hb, -, r⟩ := Classical.epsilon_spec (p := fun q : Point 1 => ∃ κ, Polar.HasLabel K' (Tube.view c 1) κ q) ⟨q, _, b', hb', rfl, r'⟩
  rw [graphOf]; generalize Classical.epsilon (α := Point 1) _ = q at r
  have len := (length_eq hb r).2; have d := (depth_eq hb r).1
  rw [Patch.view_one_mirror_z, Tube.view_z] at len
  rw [Tube.view_z, Tube.view, depth_smul] at d
  rw [norm_div, norm_pow, Complex.norm_of_nonneg (by positivity)]
  have pa := norm_nonneg (q.1 0 0); have pb := norm_nonneg (q.2.1 0 * q.2.2 0)
  generalize ‖q.1 0 0‖ = a, ‖q.2.1 0 * q.2.2 0‖ = b at len d pa pb
  have big : 9 < a / b := by
    have := Real.log_le_sub_one_of_pos (show 0 < max (a / b) 1 by positivity)
    exact (lt_max_iff.1 (show 9 < max (a / b) 1 by nlinarith)).resolve_right (by simp)
  replace pb := pb.lt_of_ne' (by rintro rfl; norm_num at big)
  rw [max_eq_left (by linarith)] at d; rw [lt_div_iff₀ pb] at big
  replace pa : 0 < a := by linarith
  rw [spot, d, mul_div_cancel_left₀ _ z.ne', Real.exp_neg, Real.exp_log (by positivity), show c.mirror.z / c.z * (1 + (a / b)⁻¹ ^ 2) = (a ^ 2)⁻¹ by rw [← len]; field_simp,
    Real.log_inv] at small
  have lo : 4 / 5 ≤ a ^ 2 := by linarith [Real.log_le_sub_one_of_pos (pow_pos pa 2)]
  have up : a ^ 2 ≤ (4 / 5)⁻¹ := le_inv_of_le_inv₀ (by simp) (by linarith [Real.one_sub_inv_le_log_of_pos (pow_pos pa 2)])
  rw [← len, mul_div_cancel_left₀ _ z'.ne']
  refine ⟨z', by grw [← lo, ← sq_nonneg b]; linarith, ?_, ?_⟩
  · grw [show b ≤ a / 9 by linarith, show a ^ 4 / (a ^ 2 + (a / 9) ^ 2) ^ 5 = (81 / 82) ^ 5 / (a ^ 2) ^ 3 by field_simp; norm_num, up]; norm_num
  grw [← sq_nonneg b, show a ^ 4 / (a ^ 2 + 0) ^ 5 = 1 / (a ^ 2) ^ 3 by rw [add_zero]; field_simp, ← lo]; norm_num

theorem TubeFamily.IsBand.exists_strip (h : IsFamily pr) (β : ℂ) {w : ℝ} (pos : 0 < w) {l : ℕ} (deep : 1 ≤ l) :
    ∃ Q, IsStrip (fun p => (pr p).chain.z) V (fun p => graphOf K' (pr p).det) β w l Q ∧ IsBasic (fun p => (pr p).det) 0 (-Q) ∧
      ∀ p, ‖graphOf K' (pr p).det - β‖ ≤ w / 8 → min (pr p).chain.z (V p - l * (pr p).chain.z) ≤ max (Q p) 0 := by
  obtain ⟨⟨S, basic, -, le, k⟩, f, e⟩ := And.intro (Exact.exists_strip hi two rot h.dets β pos) (exists_anomaly (Graph.base n))
  simp only [(legs_det _).1] at le
  replace k {p} z (on : 0 < V p - l * (pr p).chain.z) :=
    have g := band.graph_mem hi two rot near one z ((le_mul_of_one_le_left z.le (mod_cast deep)).trans_lt (sub_pos.1 on)); k p g.1 g.2.1
  replace basic : IsBasic (fun p => (pr p).det) 0 (-fun p => min (S p) (V p - l * (pr p).chain.z)) :=
    (basic.sup (band.base.basic.add (((IsBasic.unit f).sup .zero).smul l.cast_nonneg))).congr fun p => by simp [e, (legs_det _).1, ← max_neg_neg, neg_add_eq_sub]
  refine ⟨_, ⟨pos.le, basic.convex h.dets (zero_mem _), fun p => min_le_of_left_le (le p), fun {p} on => ?_⟩, basic, fun p small => (le_or_gt _ 0).elim le_max_of_le_right fun on => ?_⟩
  all_goals obtain ⟨a, b⟩ := lt_min_iff.1 on
  · exact ⟨(k (a.trans_le (le p)) b).1 a, sub_pos.1 b⟩
  rw [(k a b).2 small, (legs_det _).1]; exact le_max_left ..

end FormsAsCovers.Summit.Exact
