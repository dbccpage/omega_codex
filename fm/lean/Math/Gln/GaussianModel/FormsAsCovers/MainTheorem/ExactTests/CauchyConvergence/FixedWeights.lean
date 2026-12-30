import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PatchDecomposition

noncomputable section
namespace FormsAsCovers.Infinity.True

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)
open Grand.Limit (Divisors IsConvex)
open Capelli (Mat)
open Polar (pol convex_divisor_aux_of_bounded)

variable {P : Type} {Y : Space P} {n m l : ℕ} {F : Setup Y} {τ V W E : P → ℝ} {U : Ultrafilter P} {π : Patches P} {y₀ η t c : ℝ}

variable (F W U π) in
def Still (i : ℕ) (t ε : ℝ) : Prop := (t = 0 ∧ ‖F.cls (F.near F.z U) (π.Θ i)‖ ≤ ε) ∨
  ∀ δ > 0, ∀ᶠ p in F.near F.z U, ∀ d ∈ Set.Icc 0 (W p), |π.w i p * min d (π.e i p) - t * d| ≤ δ * d

theorem still_off {i} (h : ∀ᶠ p in F.near F.z U, π.e i p = 0) (_ : 0 ≤ c) : Still F W U π i 0 c := .inr fun δ p => h.mono fun _ e d m => by simpa [e, m.1] using mul_nonneg p.le m.1

theorem still_small {i} (h : ‖F.cls (F.near F.z U) (π.Θ i)‖ ≤ c) : Still F W U π i 0 c := .inl ⟨rfl, h⟩

variable {A : Norm.Atlas (m + 2) F.toFibre} {x : Point (m + 2)} {f : Mat (m + 2) → ℂ} {ω : Point (m + 2) → Jet (m + 2)}

set_option maxHeartbeats 400000 in
theorem still_at (conv : A.Converges U x) (b : Beside A t x) (on : ∀ᶠ p in U, 0 < F.z p) (inV : ∀ᶠ p in F.near F.z U, 0 < V p) (le : V ≤ W) (pe : ∀ i, 0 ≤ π.e i)
    (real : HasForm A x (m + 1) 0 (Complex.I • thomForm x)) {B S δ C} {h : ℕ → Mat (m + 2) → ℝ} (good : Good A f ω B t x) (pS : 0 < S)
    (sum : HasSum (fun i => π.c i * h i x.1) (f x.1).re) (tail : HasSum (fun i => |π.c (i + l)|) δ) (cov : ∀ i, Covers A V W π C x i (h i))
    (small : (l + 2) ^ C * t ≤ 1) (lc : S * t * rate F ^ (m + 1) ≤ c)
    (moderate : Thom.rho x ≤ t → Moderate A.Γ ((l + 2) ^ C) x → Size (A.short x) (2 * (m + 1)) (thomForm x) S ∧
      (t ^ 6 ≤ Thom.rho x → Size (A.short x) (2 * (m + 1)) (thomForm x) (S * t))) :
    ∃ s : ℕ → ℝ, (∀ i, |s i| ≤ 1) ∧ (∀ i < l, Still F W U π i (s i) c) ∧ ∀ {Q v ε}, HasForm A x (m + 1) Q v → Size (A.short x) (2 * (m + 1)) ((ω x).1 - v) ε →
      ‖F.cls (F.near F.z U) (Q - ∑ i ∈ range l, (π.c i * s i) • π.Θ i)‖ ≤ (ε + (B * t + (δ * S + B / S))) * rate F ^ (m + 1) := by
  have pt := b.pos; have := rate_pos (F := F); have := good.value.nonneg; have pδ := tail.nonneg fun _ => abs_nonneg _; have := Thom.rho_nonneg x
  have pc : 0 ≤ c := lc.trans' (by positivity)
  have active (i) (lt : i < l) : (∀ᶠ p in F.near F.z U, π.e i p = 0) ∨
      (∀ c : ℂ, HasForm A x (m + 1) (c.re • π.Θ i) (c • thomForm x)) ∧ Thom.rho x ≤ t ∧ Moderate A.Γ ((l + 2) ^ C) x :=
    (cov i).active.imp (fun h => inV.mp (h.near conv b.mem)) <| .imp_right <| .imp (fun h => le_of_pow_le_pow_left₀ four_ne_zero pt.le (by
      grw [h, b.eq, lt, pow_succ' t 7, ← mul_assoc, small, one_mul]; exact pow_le_pow_of_le_one pt.le b.one (by simp))) fun h => Moderate.mono h (by grw [lt])
  obtain edge | core := le_total (t ^ 6) (Thom.rho x)
  · refine ⟨0, by simp, fun i lt => (active i lt).elim (still_off · pc) fun a => still_small
      ((HasForm.norm_le conv b.mem on (by simpa using a.1 1) ((moderate a.2.1 a.2.2).2 edge)).trans lc), fun {Q v ε} form size => ?_⟩
    simpa using form.norm_le conv b.mem on (sub_sub_cancel (ω x).1 v ▸ ((good.edge edge).sub size).of_le (by linarith [show 0 ≤ δ * S + B / S by positivity]))
  have inside (i) (lt : i < l) := (cov i).core (by
    grw [core, lt, pow_succ' t 5, ← mul_assoc, small, one_mul, b.eq, ← pow_mul]; exact pow_le_pow_of_le_one pt.le b.one (by simp))
  have zero (i) (lt : i < l) (off : ∀ᶠ p in F.near F.z U, π.e i p = 0) : h i x.1 = 0 := by_contra fun ne => by
    obtain ⟨p, a, v, e⟩ := (((Around.near (A := A) ((Eventually.and (inside i lt) (((cov i).smooth.continuous.comp continuous_fst).continuousAt.eventually_ne ne)).mono
      fun y h p a v => h.1 p a v h.2) conv b.mem).and (inV.and off)).filter_mono (le_near on)).exists
    linarith [a v, le p]
  refine ⟨(h · x.1), fun i => (cov i).abs_le, fun i lt => ?_, fun {Q v ε} form size => ?_⟩
  · obtain off | a := active i lt
    · simp only [zero i lt off]; exact still_off off pc
    refine .inr fun δ pδ => inV.mp (Around.near (A := A) ?_ conv b.mem)
    filter_upwards [((cov i).smooth.continuous.comp continuous_fst).tendsto x (Metric.closedBall_mem_nhds _ pδ), inside i lt, (cov i).weight] with y near inside weight p a v d ⟨pos, top⟩
    suffices π.w i p * min d (π.e i p) = h i y.1 * d by rw [this, ← sub_mul, abs_mul, abs_of_nonneg pos]; exact mul_le_mul_of_nonneg_right near pos
    obtain e | ne := eq_or_ne (h i y.1) 0
    · obtain k | k := (show 0 ≤ π.e i p from pe i p).eq_or_lt
      · simp [e, ← k, pos]
      · simp [weight p a k, e]
    rw [weight p a ((v.trans_le (le p)).trans_le (inside p a v ne)), min_eq_left (top.trans (inside p a v ne))]
  obtain ⟨close, S', size', le'⟩ := good.core core
  have patches : HasForm A x (m + 1) (∑ i ∈ range l, (π.c i * h i x.1) • π.Θ i) (∑ i ∈ range l, ((π.c i * h i x.1 : ℝ) : ℂ) • thomForm x) :=
    hasForm_sum fun i lt => (active i lt).elim (fun off => by simpa [zero i lt off] using HasForm.zero) fun a => a.1 (π.c i * h i x.1 : ℝ)
  have rest : ‖(f x.1).re - ∑ i ∈ range l, π.c i * h i x.1‖ ≤ δ :=
    ((hasSum_nat_add_iff' l).2 sum).norm_le_of_bounded tail fun i => (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) (cov _).abs_le)
  replace rest : Size (A.short x) (2 * (m + 1)) ((((f x.1).re - ∑ i ∈ range l, π.c i * h i x.1 : ℝ) : ℂ) • thomForm x) (δ * S + B / S) := by
    by_cases k : Size (A.short x) (2 * (m + 1)) (thomForm x) S
    · exact (k.smul _).of_le (le_add_of_le_of_nonneg (by grw [Complex.norm_real, rest]) (by positivity))
    have big : S ≤ S' := le_of_not_ge (mt size'.of_le k)
    have := pS.trans_le big
    rw [sum_eq_zero fun i lt => by rw [zero i (mem_range.1 lt) ((active i (mem_range.1 lt)).resolve_right fun a => k (moderate a.2.1 a.2.2).1), mul_zero], sub_zero]
    exact (size'.smul _).of_le (le_add_of_nonneg_of_le (by positivity) (by grw [Complex.norm_real, Real.norm_eq_abs, Complex.abs_re_le_norm, big, ← le']; exact le_of_eq (by field_simp)))
  refine (hasForm_sub form (add_zero (_ : Tests.Poly P) ▸ patches.add (smul_zero (A := Tests.Poly P) (f x.1).im ▸ hasForm_smul real (f x.1).im))).norm_le conv b.mem on ?_
  convert size.neg.plus (close.plus rest) using 1
  rw [← sum_smul, ← Complex.ofReal_sum, Complex.ofReal_sub]
  linear_combination (norm := module) (-(f x.1).re_add_im) • thomForm x

set_option maxHeartbeats 400000 in
theorem eventually_still (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (one : y₀ ≤ 1) {b C}
    (shape : IsShape y₀ A f ω b) (dV : V ∈ Y.Div) (pe : ∀ i, 0 ≤ π.e i) (real : ∀ x ∈ A.Ω, HasForm A x (m + 1) 0 (Complex.I • thomForm x))
    (rapid : ∀ q : ℕ, Summable fun i : ℕ => |π.c i| * (i + 2) ^ q)
    (covers : ∀ x ∈ A.points V, ∃ h : ℕ → Mat _ → ℝ, HasSum (fun i => π.c i * h i x.1) (f x.1).re ∧ ∀ i, Covers A V W π C x i (h i)) (q : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ {U : Ultrafilter P} {x}, A.Converges U x → x ∈ A.Ω → Level F W l U → (∀ᶠ p in U, F.z p ≤ 2 * V p) →
      ∃ s : ℕ → ℝ, (∀ i, |s i| ≤ 1) ∧ (∀ i < l, Still F W U π i (s i) ((l + 2) ^ q)⁻¹) ∧ ∀ {Q ε}, Approx U A ω Q ε →
        ‖F.cls (F.near F.z U) (Q - ∑ i ∈ range l, (π.c i * s i) • π.Θ i)‖ ≤ ε * rate F ^ (m + 1) + ((l + 2) ^ q : ℝ)⁻¹ := by
  obtain ⟨a, low, lC⟩ := ((h.exists_low fit one).and (eventually_gt_atTop C)).exists
  obtain ⟨e, thom⟩ := fit.exists_thom
  obtain ⟨k, frame⟩ := fit.crude.frame
  have := rate_pos (F := F); have := linearApproxConst_pos (m := m) (F := F)
  obtain ⟨u, u₁, u₂, u₃⟩ := ((convex_divisor_aux_of_bounded fun L => 2 * ((L ^ a) ^ b) ^ e).and ((convex_divisor_aux_of_bounded fun L => ((L ^ a) ^ b) ^ e * (1 + ((L ^ a) ^ b) ^ e)).and
    (convex_divisor_aux_of_bounded fun L => (L ^ a) ^ b * (3 * rate F ^ (m + 1) * L ^ q)))).exists
  obtain ⟨r, r₀, r₁, r₂, r₃⟩ := ((convex_divisor_aux_of_bounded (· ^ C)).and ((convex_divisor_aux_of_bounded fun L => L ^ u * (3 * rate F ^ (m + 1) * L ^ q)).and ((convex_divisor_aux_of_bounded (· ^ u)).and
    (convex_divisor_aux_of_bounded fun L => (L * (L ^ a) ^ b) ^ C * ((m + 2 : ℕ) * (L ^ a) ^ b) * L ^ u * (2 * ((L ^ a) ^ b) ^ 3 * (1 + Fintype.card (Idx (m + 2)) * ((L ^ a) ^ b) ^ k) ^ 2) *
      linearApproxConst m F * L ^ q)))).exists
  filter_upwards [eventually_exp r one_pos, (tendsto_sum_nat_add fun i => |π.c i| * (i + 2) ^ r).eventually_le_const one_pos] with l small tail U x conv mem level on
  have inV : ∀ᶠ p in F.near F.z U, 0 < V p := (near_of (Y.Div.smul_mem 2 dV) on).mono (by simp)
  obtain ⟨t, beside, lt, -, low⟩ := low conv mem level (le_near level.pos inV)
  have two : (2 : ℝ) ≤ l + 2 := by simp
  obtain ⟨y, same, p, good, bounds⟩ := shape.good beside (two.trans (le_self_pow₀ (by linarith) (by omega))) low
  replace conv := converges_same conv same; replace beside := beside.same fit same
  obtain ⟨w, sum, cov⟩ := covers y (conv.mem_points beside.mem (le_near level.pos inV))
  have pt := beside.pos
  replace lt : t ≤ 1 / (l + 2) ^ r := lt.trans ((le_div_iff₀' (by positivity)).2 small)
  have light : Summable fun i => |π.c (i + l)| := (summable_nat_add_iff (f := (|π.c ·|)) l).2 (by simpa using rapid 0)
  replace tail : ∑' i, |π.c (i + l)| ≤ 1 / (l + 2) ^ r := (le_div_iff₀ (by positivity)).2 <| tail.trans' <|
    hasSum_le (fun i => by gcongr; omega) (light.hasSum.mul_right _) ((summable_nat_add_iff (f := fun i => |π.c i| * (i + 2) ^ r) l).2 (rapid r)).hasSum
  refine (still_at (S := (l + 2) ^ u) conv beside level.pos inV h.le pe (real y beside.mem) good (by positivity) sum light.hasSum cov
    (by grw [lt, r₀ _ two]; exact le_of_eq (by field_simp)) (by grw [lt, ← r₁ _ two]; field_simp; simp) fun ρ mod => ?_).imp fun s => .imp_right <| .imp_right fun k Q ε close => ?_
  swap
  · obtain ⟨v, form, size⟩ := close y beside.mem conv
    refine (k form size).trans ?_
    grw [tail, ← r₁ _ two, lt, ← r₂ _ two]; nth_grw 1 4 [← u₃ _ two]; exact le_of_eq (by field_simp; ring)
  replace bounds := bounds (rho_same same ▸ ρ.trans beside.one) ((mod.same same).mono (pow_le_pow_right₀ (by linarith) lC.le))
  obtain ⟨size, edge⟩ := thom beside bounds p (ρ.trans beside.one)
  replace size := size.of_le (u₁ _ two)
  refine ⟨size, fun k => (edge k).of_le (by grw [ρ, ← u₂ _ two]; linarith)⟩

end FormsAsCovers.Infinity.True
