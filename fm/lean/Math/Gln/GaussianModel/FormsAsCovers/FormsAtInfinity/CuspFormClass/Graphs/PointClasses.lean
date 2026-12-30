import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.GreenApproximation
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PointsToComplexes

namespace FormsAsCovers.Infinity.True.Single

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} [Fintype ι] {Y : Space P} {m l q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D S v : P → ℝ} {U : Ultrafilter P} {π : Patches P} {y₀ η a b c d R K : ℝ}
  {ξ Q : Tests.Poly P} {g : F.coords} {ζ : ℕ → Tests.Poly P}

def HasScaleNormBound (F : Setup Y) (Z : Y.Convex) (U : Ultrafilter P) (ξ : Tests.Poly P) (a b : ℝ) : Prop := ∀ N : ℕ, ‖(long N F Z).cls (F.near F.z U) ξ‖ ≤ a / (N + 1) + b

theorem HasScaleNormBound.mono (h : HasScaleNormBound F Z U ξ a b) (l : a ≤ c) (k : b ≤ d) : HasScaleNormBound F Z U ξ c d := fun N => by grw [h N, l, k]

theorem HasScaleNormBound.add (h : HasScaleNormBound F Z U ξ a b) (k : HasScaleNormBound F Z U Q c d) : HasScaleNormBound F Z U (ξ + Q) (a + c) (b + d) := fun N => by
  grw [map_add, norm_add_le, h N, k N, add_div, add_add_add_comm]

theorem slim_of_norm_cls_le (mem : ξ ∈ F.polys) (h : ‖F.cls (F.near F.z U) ξ‖ ≤ b) : HasScaleNormBound F Z U ξ 0 b := fun _ => by grw [norm_long mem, h, zero_div, zero_add]

theorem HasScaleNormBound.congr (h : HasScaleNormBound F Z U ξ a b) (i : ξ ∈ F.polys) (j : Q ∈ F.polys) (e : F.cls (F.near F.z U) Q = F.cls (F.near F.z U) ξ) : HasScaleNormBound F Z U Q a b :=
  fun N => cls_long (N := N) (Z := Z) j i e ▸ h N

theorem hasScaleNormBound_mul (tame : v ∈ F.Tame) (p : 0 < R) (d : Y.Dominates (R • Z.1) v) (mem : Q ∈ F.polys) (h : ‖F.cls (F.near F.z U) Q‖ ≤ c) :
    HasScaleNormBound F Z U (X v * Q) (R * largeScaleNormConstant F Z * c) 0 := fun N => by
  rw [map_mul, add_zero, mul_div_right_comm]
  exact norm_mul_le_of_le ((exists_scale_free_class_norm_bound F Z).choose_spec.2 N _ v tame R p (semi_of_convex d.1) (semi_of_convex d.2)) ((norm_long mem).trans h)

structure IsSingle (A : Norm.Atlas (m + 2) F.toFibre) (S : P → ℝ) (ω Δ : Point (m + 2) → Jet (m + 2)) (b : Finset ℂ) : Prop where
  closed : ∀ x ∈ A.points S, (Δ x).2 = -(ω x).2
  green : Approaches A S (m + 1) Δ
  bounded : ∃ B, ∀ {t x}, x ∈ A.points S → Beside A t x → ∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ y).1 B
  short : ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ {t x}, x ∈ A.points S → Beside A t x → t ≤ δ → (∃ c ∈ b, ‖detAt x - c‖ ≤ δ) →
    ∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ y).1 ε

theorem exists_exp_le (q : ℕ) : ∃ C > 0, ∀ l : ℕ, Real.exp (-l / 2) * (l + 2) ^ q ≤ C / (l + 2) := ⟨2 ^ (q + 1) * (Real.exp 1 * (q + 1).factorial), by positivity, fun l => by
  have := (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp ((l + 2) / 2) (by positivity) (q + 1))
  rw [div_pow, div_le_iff₀ (by positivity), add_div, div_self two_ne_zero, Real.exp_add] at this
  grw [le_div_iff₀ (by positivity), mul_assoc, ← pow_succ, this, neg_div, Real.exp_neg]; apply le_of_eq; field_simp⟩

theorem IsSingle.hasScaleNormBound_poly {A : Norm.Atlas (m + 2) F.toFibre} {f ω Δ b k} (h : IsSingle A S ω Δ b) (slender : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (one : y₀ ≤ 1)
    (narrow : IsNarrow A Z.1) (shape : IsShape y₀ A f ω k) (base : OnBase Z g R) : ∀ᶠ B in atTop, ∀ {ε} {G : List (Term F (m + 1))},
      (∀ x ∈ A.points S, ∃ w, A.Presents x G w ∧ A.JetLE x (m + 1) (Δ x - jet w x) ε) → ∀ {U : Ultrafilter P} {x l c}, A.Converges U x → x ∈ A.Ω → Level F W l U →
      (∀ᶠ p in U, 0 < V p) → (∀ᶠ p in U, 0 < S p) → (∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ y).1 c) →
      HasScaleNormBound F Z U (poly g G) (B * (1 / (l + 2)) + B * c) (B * ε) := by
  obtain ⟨a, pa, low⟩ := ((eventually_ne_atTop 0).and (slender.exists_low fit one)).exists
  obtain ⟨C, pC, rest⟩ := exists_rest (n := m + 2) m F Z
  obtain ⟨E, pE, decay⟩ := exists_exp_le (a * k)
  have pR := base.pos; have := large_scale_norm_const_pos (F := F) (Z := Z); have := rate_pos (F := F)
  filter_upwards [eventually_ge_atTop (C * R * E), eventually_ge_atTop (R * largeScaleNormConstant F Z * rate F ^ (m + 1)),
    eventually_ge_atTop (C * R + R * largeScaleNormConstant F Z * rate F ^ (m + 1))] with B B₁ B₂ B₃ ε G close U x l c conv mem level on inside ⟨y', same', size⟩ N
  have point {y} (same : Same A.Γ x y) := (converges_same conv same).mem_points (mem_same fit mem same) inside
  have at' {y} same := close y (point same)
  obtain ⟨w, present, near⟩ := at' same'
  have pε := near.1.nonneg; have pc := size.nonneg
  have main := hasScaleNormBound_mul g.2.one pR base.first frozen_mem ((hasForm_frozen (converges_same conv same') (mem_same fit mem same') level.pos present).norm_le
    (c := c + ε) (converges_same conv same') (mem_same fit mem same') level.pos (by simpa [jet] using size.sub near.1)) N
  obtain ⟨t, beside, small, -, low⟩ := low conv mem level on
  obtain ⟨y, same, -, good, -⟩ := shape.good beside (le_trans (by simp) (le_self_pow₀ (by linarith [l.cast_nonneg (α := ℝ)]) pa)) low
  obtain ⟨w, present, near⟩ := at' same
  obtain ⟨u, factor, short⟩ := good.factor
  replace beside := beside.same fit same
  have pt := beside.pos
  replace rest := rest (converges_same conv same) beside.mem level.pos base (pow_pos pt 7) (pow_le_one₀ pt.le beside.one) beside.det_le.1 beside.det_le.2
    (by simpa only [← pow_mul] using narrow y beside.mem beside.det t pt beside.eq) (a := -u) present near (by simp [h.closed y (point same), factor]) (short · |>.neg) N
  grw [pow_le_of_le_one pt.le beside.one (by simp : 7 ≠ 0), small, ← pow_mul, decay] at rest
  grw [← sub_add_cancel (poly g G) (X (F.z * g.1) * frozen U G), map_add, norm_add_le, rest, main, ← mul_le_mul_of_nonneg_right B₂ pc, ← mul_le_mul_of_nonneg_right B₃ pε, ← B₁]
  linear_combination div_le_self (show 0 ≤ R * largeScaleNormConstant F Z * rate F ^ (m + 1) * ε by positivity) (show (1 : ℝ) ≤ N + 1 by simp)

variable {A : ι → Norm.Atlas (m + 2) F.toFibre} {ω Δ : ι → Point (m + 2) → Jet (m + 2)}

omit [Fintype ι] in
theorem hasScaleNormBound_band (s : Sound q F Z τ V W D π K) (pt : Pointwise m F Z τ V W π (Follows A ω)) (computes : Computes m A τ V W D ω ζ) (mem : ∀ j, ζ j ∈ F.polys)
    (dom : Y.Dominates Z.1 D) : ∃ B > 0, ∀ L : ℕ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ l < L, ∀ U, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, F.z p ≤ V p) →
      HasScaleNormBound F Z U (ζ j) B ε ∧ (F.cls (F.near F.z U) (X D) = 0 → HasScaleNormBound F Z U (ζ j) (B / (l + 2)) ε) := by
  obtain ⟨B, pB, green⟩ := pt.green (q + 1)
  have := large_scale_norm_const_pos (F := F) (Z := Z); have := linearApproxConst_pos (F := F) (m := m)
  refine ⟨B + 1 * largeScaleNormConstant F Z * B, by positivity, fun L ε₀ p₀ => ?_⟩
  obtain ⟨ε, pε, small⟩ := ((Continuous.tendsto' (f := fun ε => (ε + ε) * ((L + 2) ^ q * linearApproxConst m F) + B * ε) (by fun_prop) 0 0 (by simp)).eventually_le_const p₀).exists_gt
  obtain ⟨G, green⟩ := green L ε pε
  filter_upwards [computes L ε pε] with j computes l lt U fin level on
  obtain ⟨green, follows⟩ := green l lt U level ((on.and level.pos).mono fun _ h => by linarith [h.1, h.2])
  replace computes := computes U fin (on.and (level.mono fun p h => h.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))))
  obtain ⟨d, ed, base, -⟩ := s.cutoff l
  replace ed : F.z * d.1 =ᶠ[F.near F.z U] D := ed ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
  have first : ‖F.cls (F.near F.z U) (ζ j - poly d G)‖ ≤ (ε + ε) * ((L + 2) ^ q * linearApproxConst m F) := by
    by_cases! h : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
    swap
    · rw [map_sub, computes.1 (⟨fin.1, h ·⟩), follows.1 (⟨fin.1, h ·⟩), sub_self, norm_zero]; positivity
    obtain ⟨k, x, i, conv⟩ := h
    obtain ⟨_, _, p₁, l₁, e₁⟩ := computes.2 k x i conv
    obtain ⟨_, _, p₂, l₂, e₂⟩ := follows.2 k x i conv
    obtain ⟨Λ, norm, -, eq⟩ := (sized_mono (S := (L + 2) ^ q) base.toSized (by gcongr)).exists_linear conv i fin.1 m
    rw [map_sub, e₁ d ed, e₂, eq p₁, eq p₂, ← Λ.map_sub]
    exact norm _ _ ((l₂.sub l₁).congr (sub_sub_sub_cancel_left ..).symm le_rfl)
  have half : B / (l + 2) ≤ B := div_le_self pB.le (by linarith [l.cast_nonneg (α := ℝ)])
  have second : HasScaleNormBound F Z U (poly d G - X (F.z * d.1) * frozen U G) (B / (l + 2)) (B * ε) := fun N => by
    grw [green.rest N base, ← mul_le_mul_of_nonneg_right half pε.le]; apply le_of_eq; field_simp; ring
  have both := ((slim_of_norm_cls_le (sub_mem (mem j) (poly_mem _ _)) first).add second).mono (zero_add _).le small
  have i := mul_mem (X_mem d.2.one) (frozen_mem (U := U) (G := G))
  have e := Near.Arch.cls_congr ed d.2.one s.tame
  refine ⟨?_, fun flat => ?_⟩
  · simpa using (both.mono half le_rfl).add ((hasScaleNormBound_mul s.tame one_pos (by simpa) frozen_mem green.bound).congr (mul_mem (X_mem s.tame) frozen_mem) i (by rw [map_mul, map_mul, e]))
  simpa using (both.mono (c := (B + 1 * largeScaleNormConstant F Z * B) / (l + 2)) (by gcongr; exact le_add_of_nonneg_right (by positivity)) le_rfl).add
    (slim_of_norm_cls_le (b := 0) i (by rw [map_mul, e, flat, zero_mul, norm_zero]))

variable (Z τ W D S g ζ A) in
structure IsShifted (b : Finset ℂ) (B : ℝ) (ξ : ℕ → Tests.Poly P) : Prop where
  pos : 0 < B
  mem (i : ℕ) : ξ i ∈ F.polys
  bound (i : ℕ) {l : ℕ} {U : Ultrafilter P} : Level F W l U → (∀ᶠ p in U, 0 < S p) → HasScaleNormBound F Z U (ξ i) B (1 / (i + 1))
  small : ∀ ε > 0, ∃ δ > 0, ∀ᶠ l in atTop, ∀ (i : ℕ) U, Level F W l U → (∀ᶠ p in U, 0 < S p) →
    (∀ᶠ p in U, ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∃ c ∈ b, ‖detAt x - c‖ ≤ δ) → HasScaleNormBound F Z U (ξ i) ε (1 / (i + 1))
  closed (i L : ℕ) : ∀ᶠ j in atTop, ∀ l < L, ∀ U, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, 0 < S p) → F.z * g.1 =ᶠ[F.near F.z U] D →
    F.co (F.near F.z U) g = 0 → ‖F.cls (F.near F.z U) (ζ j + ξ i)‖ ≤ 1 / (i + 1)

theorem near_of_converges {n} {A : Norm.Atlas n F.toFibre} {b : Finset ℂ} {x δ} (conv : A.Converges U x) (mem : x ∈ A.Ω)
    (h : ∀ᶠ p in U, ∀ x ∈ A.Ω, A.At p x → ∃ c ∈ b, ‖detAt x - c‖ ≤ δ) : ∃ c ∈ b, ‖detAt x - c‖ ≤ δ := by
  by_contra! far
  obtain ⟨p, h, y, ⟨mem, far⟩, on⟩ := (h.and (conv _ (inter_mem (A.isOpen.mem_nhds mem) (b.eventually_all.2 fun c m =>
    (Polar.continuous_det.sub continuous_const).norm.continuousAt.eventually_const_lt (far c m))))).exists
  exact (h y mem on).elim fun c h => h.2.not_gt (far c h.1)

theorem sum_cases (slender : ∀ k, IsSlender (A k).At F.z τ V W y₀ η) (fit : ∀ k, Fit (A k) y₀) (one : y₀ ≤ 1)
    (apart : ∀ {j k p x y}, (A j).At p x → (A k).At p y → x ∈ (A j).Ω → y ∈ (A k).Ω → j = k) {G : ι → List (Term F (m + 1))} (dies : ∀ k, ∀ a ∈ G k, IsNegligibleCoordinate (A k) a.f)
    (level : Level F W l U) (on : ∀ᶠ p in U, 0 < V p) (g) : ((∀ k, (A k).Escapes F.z U) → F.cls (F.near F.z U) (∑ k, poly g (G k)) = 0) ∧
    ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → F.cls (F.near F.z U) (∑ k, poly g (G k)) = F.cls (F.near F.z U) (poly g (G k)) := by
  have zero k (esc : ∀ x ∈ (A k).Ω, ¬(A k).Converges U x) : F.cls (F.near F.z U) (poly g (G k)) = 0 := by
    obtain ⟨C, near⟩ := (slender k).near
    rw [cls_poly]
    refine List.sum_eq_zero (List.forall_mem_map.2 fun a m => mul_eq_zero_of_left (dies k a m U ⟨⟨level.pos, esc⟩, _, Real.exp_pos (-4 * (l + 1) - C), ?_⟩ g) _)
    filter_upwards [on, level, level.pos] with p on level z x m a
    exact le_trans (Real.exp_le_exp.2 (by linarith [(div_le_iff₀ z).2 level.2])) (near p x a ((A k).ne m).2.2 ((fit k).small m) on).2
  refine ⟨fun h => (map_sum ..).trans (sum_eq_zero fun k _ => zero k (h k).2),
    fun k x m conv => (map_sum ..).trans (Fintype.sum_eq_single k fun j ne => zero j fun y n c => ne ?_)⟩
  obtain ⟨p, ⟨_, n, c⟩, _, m, a⟩ := ((c _ ((A j).isOpen.mem_nhds n)).and (conv _ ((A k).isOpen.mem_nhds m))).exists
  exact apart c a n m

variable (A S Δ) in
structure IsChoice (G : ℕ → ι → List (Term F (m + 1))) : Prop where
  dies (i : ℕ) (k : ι) : ∀ a ∈ G i k, IsNegligibleCoordinate (A k) a.f
  close : ∀ ε > 0, ∀ᶠ i in atTop, ∀ k, ∀ x ∈ (A k).points S, ∃ w, (A k).Presents x (G i k) w ∧ (A k).JetLE x (m + 1) (Δ k x - jet w x) ε

set_option maxHeartbeats 400000 in
theorem exists_shifted {f : ι → _} {b} (h : ∀ k, IsSingle (A k) S (ω k) (Δ k) b) (below : ∀ p, 0 < S p → F.z p ≤ V p)
    (slender : ∀ k, IsSlender (A k).At F.z τ V W y₀ η) (fit : ∀ k, Fit (A k) y₀)
    (one : y₀ ≤ 1) (narrow : ∀ k, IsNarrow (A k) Z.1) (shape : ∀ k, ∃ e, IsShape y₀ (A k) (f k) (ω k) e) (base : OnBase Z g R) (computes : Computes m A τ V W D ω ζ)
    (apart : ∀ {j k p x y}, (A j).At p x → (A k).At p y → x ∈ (A j).Ω → y ∈ (A k).Ω → j = k) :
    ∃ B G, IsChoice S A Δ G ∧ IsShifted Z τ W D S g ζ A b B fun i => ∑ k, poly g (G i k) := by
  obtain ⟨B, pB, big, slim⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (2 * (R * linearApproxConst m F))).and
    (eventually_all.2 fun k => (h k).hasScaleNormBound_poly (slender k) (fit k) one (narrow k) (shape k).choose_spec base))).exists
  obtain ⟨S, pS, top⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (h k).bounded.choose)).exists
  have pos (i : ℕ) : 0 < 1 / (i + 1) / B := by positivity
  have error (i : ℕ) := (mul_div_cancel₀ (1 / (i + 1) : ℝ) pB.ne').le
  choose G dies close using fun i k => (h k).green _ (pos i)
  have mem i : ∑ k, poly g (G i k) ∈ F.polys := sum_mem fun _ _ => poly_mem _ _
  have cases i {l U} (level : Level F W l U) (on : ∀ᶠ p in U, F.z p ≤ V p) : (∀ᶠ p in U, 0 < V p) ∧
      ((∀ k, (A k).Escapes F.z U) ∧ F.cls (F.near F.z U) (∑ k, poly g (G i k)) = 0 ∨ ∃ k x t, (A k).Converges U x ∧ Beside (A k) t x ∧ t ≤ Real.exp (-l / 2) ∧
        F.cls (F.near F.z U) (∑ k, poly g (G i k)) = F.cls (F.near F.z U) (poly g (G i k))) := by
    replace on := (level.pos.and on).mono fun _ h => h.1.trans_le h.2
    have sum := sum_cases slender fit one apart (dies i) level on g
    use on
    by_cases! h : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
    swap
    · exact .inl ⟨(⟨level.pos, h ·⟩), sum.1 (⟨level.pos, h ·⟩)⟩
    obtain ⟨k, x, m, conv⟩ := h
    obtain ⟨t, beside, le, -⟩ := ((slender k).exists_low (fit k) one).exists.choose_spec conv m level on
    exact .inr ⟨k, x, t, conv, beside, le, sum.2 k x m conv⟩
  have null {i U a} (p : 0 ≤ a) (z : F.cls (F.near F.z U.1) (∑ k, poly g (G i k)) = 0) : HasScaleNormBound F Z U (∑ k, poly g (G i k)) a (1 / (i + 1)) :=
    (slim_of_norm_cls_le (mem i) (by rw [z, norm_zero]; positivity)).mono p le_rfl
  refine ⟨B * (1 / 2) + B * S, G, ⟨dies, fun ε p => ((tendsto_one_div_add_atTop_nhds_zero_nat.div_const B).eventually_le_const ((zero_div B).trans_lt p)).mono
    fun i le k x m => (close i k x m).imp fun _ => .imp_right (·.congr rfl le)⟩, by positivity, mem, fun i l U level inside => ?_, fun ε pε => ?_, fun i L => ?_⟩
  · obtain ⟨on, z | ⟨k, x, t, conv, beside, -, e⟩⟩ := cases i level (inside.mono below)
    · exact null (by positivity) z.2
    exact ((slim k (close i k) conv beside.mem level on inside ((h k).bounded.choose_spec (conv.mem_points beside.mem inside) beside)).congr (poly_mem _ _) (mem i) e).mono
      (by gcongr; exacts [by simp, top k]) (error i)
  · have p : 0 < ε / 2 / B := by positivity
    obtain ⟨δ, pδ, short⟩ := (eventually_all.2 fun k => (h k).short _ p).exists_gt
    refine ⟨δ, pδ, ?_⟩
    filter_upwards [eventually_exp 0 pδ, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (ε / 2 / B))] with l deep late i U level inside near
    obtain ⟨on, z | ⟨k, x, t, conv, beside, le, e⟩⟩ := cases i level (inside.mono below)
    · exact null pε.le z.2
    refine ((slim k (close i k) conv beside.mem level on inside (short k (conv.mem_points beside.mem inside) beside (le.trans (by simpa using deep))
      (near_of_converges conv beside.mem (near.mono fun _ h => h k)))).congr (poly_mem _ _) (mem i) e).mono ?_ (error i)
    grw [(one_div_le (by positivity) p).2 (show _ ≤ (l + 2 : ℝ) by linarith), mul_div_cancel₀ _ pB.ne', add_halves]
  filter_upwards [computes L _ (pos i)] with j computes l lt U fin level inside same flat
  have on := inside.mono below
  replace computes := computes U fin (on.and (level.mono fun p h => h.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))))
  obtain ⟨on, z | ⟨k, x, t, conv, beside, -, e⟩⟩ := cases i level on
  · rw [map_add, z.2, computes.1 z.1, add_zero, norm_zero]; positivity
  obtain ⟨_, v, p₁, l₁, e₁⟩ := computes.2 k x beside.mem conv
  obtain ⟨w, p₂, l₂⟩ := close i k x (conv.mem_points beside.mem inside)
  obtain ⟨Λ, norm, prod, eq⟩ := base.toSized.exists_linear conv beside.mem fin.1 m
  replace prod := prod (f := 1) (h := 1) ((hasForm_frozen conv beside.mem fin.1 p₁).add (hasForm_frozen conv beside.mem fin.1 p₂)) (.of_forall fun _ _ _ => rfl)
  rw [one_times, mul_one, flat, zero_mul] at prod
  have sum := (Atlas.jetLE_zero.sub (l₁.add l₂)).congr rfl (zero_add _).le
  rw [map_add, e, e₁ g same, eq p₁, eq p₂, ← Λ.map_add,
    show jet v x + jet w x = (v x + w x, 0) + (0, (0 - (ω k x - jet v x + (Δ k x - jet w x))).2) from
      Prod.ext (add_zero _).symm (by simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_zero, (h k).closed x (conv.mem_points beside.mem inside)]; abel), Λ.map_add, prod, zero_add]
  refine (norm (0, _) _ ⟨.of_le .zero sum.1.nonneg, sum.2, sum.3, sum.4⟩).trans (le_trans ?_ (error i))
  rw [← linearApproxConst]; nlinarith [pos i]

end FormsAsCovers.Infinity.True.Single
