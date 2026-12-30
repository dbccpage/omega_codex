import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.Defs

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Tests Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit HasNormsOnClassAndDivisor Pulls
open FormsAsCovers.Infinity.True.Single
open MvPolynomial (X)
open Real (exp exp_pos)
open Newton (tw)
variable {P ι : Type} {Y : Space P} {m q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D E G : P → ℝ} {π : Patches P} {y₀ η a b c d K R : ℝ} {Ω Ω' : Set P}
  {ζ ξ : ℕ → Tests.Poly P} {A : ι → Norm.Atlas (m + 2) F.toFibre} {ω : ι → Point (m + 2) → Jet (m + 2)} {g : F.coords}

variable [Fintype ι] (h : Charted Z τ V W y₀ η A) {f : ι → _} (shape : ∀ k, ∃ e, IsShape y₀ (A k) (f k) (ω k) e)
include h shape

variable (V W a A ω) in
def HasValues : Prop := ∀ ε > 0, ∀ {k x l} {U : Ultrafilter P}, Level F W l U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → x ∈ (A k).Ω → (A k).Converges U x →
  ∃ Θ v, HasForm (A k) x (m + 1) Θ v ∧ Size ((A k).short x) (2 * (m + 1)) ((ω k x).1 - v) ε ∧ ‖F.cls (F.near F.z U) Θ‖ ≤ a

omit h shape in
theorem size_of_taylor {n S x ω Δ C} (t : HasTaylor (n := n) S x ω Δ C) {z : ℂ} (le : ‖z‖ ≤ 1) : Size S (2 * (n - 1)) (Δ z) (12 * C * ‖z‖) := by
  obtain ⟨a, b, -, p, q, r⟩ := t
  have := (p true).nonneg
  have norm e : ‖tw e z‖ = ‖z‖ := by cases e <;> simp [tw]
  have := (r z le).add ((Size.sum (c := ‖z‖ * C) fun e => ((p e).smul (tw e z)).of_le (by rw [norm])).add
    (Size.sum fun e => Size.sum (c := 2⁻¹ * ‖z‖ ^ 2 * C) fun f => ((q e f).smul (2⁻¹ * (tw e z * tw f z))).of_le (by simp [norm, sq])) le_rfl) le_rfl
  refine (sub_add_cancel (Δ z) _ ▸ this).of_le ?_
  grw [pow_le_of_le_one (norm_nonneg z) le three_ne_zero, pow_le_of_le_one (norm_nonneg z) le two_ne_zero]; simp; linarith

variable (A) in
def along (b : ℂ) (w : ℝ) : Set P := {p | ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∃ c ∈ roots b, ‖detAt x - c‖ ≤ w}

set_option maxHeartbeats 800000 in
theorem exists_shift {Φ} {Δ : ι → ℂ → _} (py : 0 < y₀) (expands : ∀ k, Expands (A k) (ω k) (Δ k))
    (parts : ∀ k {S}, Thom.Inside (A k) y₀ S → ∀ c ≠ 0, IsPart (A k) S (ω k) (Δ k c) c) (base : OnBase Z g R) (s : Sound q F Z τ V W (E ⊔ 0) π K) (pt : Pointwise m F Z τ V W π Φ)
    {Good : Norm.Term F (m + 1) → Prop} (built : IsBuilt Good Z W (E ⊔ 0) π ζ) (values : HasValues V W a A ω) (computes : Computes m A τ V W (E ⊔ 0) ω ζ) (polys : ∀ j, ζ j ∈ F.polys) :
    ∃ B > 0, ∀ b ≠ 0, ∃ G : ℕ → ι → List (Norm.Term F (m + 1)), Steady.IsCorrection V A b Δ G ∧
    (∀ w ≥ 0, w ≤ min ‖b‖ 1 / 8 → ∀ l : ℕ, HasDecayingNorms F Z τ W (B * (w + exp (-l / 4))) 0 (along A b w ∩ {p | F.z p < V p ∧ l * F.z p < W p}) fun j => ∑ k, poly g (G j k)) ∧
    (∀ ε > 0, ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ U k, IsFinite F τ U → Level F W k U → (∀ᶠ p in U, p ∈ along A b (‖b‖ / 8) ∧ F.z p < V p) → F.z * g.1 =ᶠ[F.near F.z U] E ⊔ 0 →
      ‖(long 0 F Z).cls (F.near F.z U) (ζ j + ∑ k, poly g (G j k) - (ζ i + ∑ k, poly g (G i k)))‖ ≤ ε) ∧
    ∀ N, ∀ ε > 0, ∀ᶠ j in atTop, ∀ U k, IsFinite F τ U → Level F W k U → (∀ᶠ p in U, p ∈ along A b (min ‖b‖ 1 / 8) ∧ F.z p < V p) → F.z * g.1 =ᶠ[F.near F.z U] E ⊔ 0 →
      ∃ Q ∈ F.polys, ‖F.cls (F.near F.z U) Q‖ ≤ B ∧ ‖(long N F Z).cls (F.near F.z U) (ζ j + ∑ k, poly g (G j k) - X (E ⊔ 0) * Q)‖ ≤ ε := by
  obtain ⟨B, pB, rest⟩ := exists_frozen h shape 0
  obtain ⟨C, pC, taylor⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 expands)).exists
  have pR := base.pos; have := large_scale_norm_const_pos (F := F) (Z := Z); have := rate_pos (F := F)
  obtain ⟨c, pc, ec⟩ : ∃ c > 0, R * largeScaleNormConstant F Z * rate F ^ (m + 1) = c := ⟨_, by positivity, rfl⟩
  obtain ⟨S, pS, multiple⟩ := exists_multiple s pt built
  obtain ⟨B', pB', eB⟩ : ∃ B' > 0, B' = |a| + S + (54 * C + 1) * rate F ^ (m + 1) := ⟨_, by positivity, rfl⟩
  refine ⟨B * R + c * (54 * C) + B', by positivity, fun b ne => ?_⟩
  have pb := norm_pos_iff.2 ne
  have sub {p} (on : 0 < sector A b V p) := have m := Set.mem_of_indicator_ne_zero on.ne'; And.intro m (on.trans_eq (Set.indicator_of_mem m _))
  choose θ single eq using fun k => exists_joined (Δ := Δ k) (s := roots b) (fun c m => parts k (S := sector A b V) (((h.slender k).inside (h.fit k) py).imp fun _ => .imp fun _ i =>
    ⟨i.1, i.2.1, fun x m => i.2.2 x ⟨m.1, closure_mono (fun _ => .imp fun _ => .imp_left fun on => (sub on).2) m.2⟩⟩) c (by rintro rfl; simpa [ne] using (mem_roots.1 m).symm))
    (central_of_slender (h.slender k) (h.fit k) h.one fun _ on => (sub on).2)
    (by positivity) roots_apart fun x mem => let ⟨U, conv, on⟩ := exists_converges (F := F) mem; near_of_converges conv mem.1 (on.mono fun p on => (sub on).1 k)
  choose G dies close using fun (j : ℕ) k => (single k).green (1 / (j + 1)) (by positivity)
  have mem j : ∑ k, poly g (G j k) ∈ F.polys := sum_mem fun _ _ => poly_mem _ _
  have late {a ε : ℝ} (p : 0 < ε) : ∀ᶠ j : ℕ in atTop, a * (1 / (j + 1)) ≤ ε := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a).eventually_le_const (by simpa)
  have cases j {U l} (level : Level F W l U) (on : ∀ᶠ p in U, p ∈ along A b (‖b‖ / 8) ∧ F.z p < V p) :
      (∀ k, (A k).Escapes F.z U) ∧ F.cls (F.near F.z U) (∑ k, poly g (G j k)) = 0 ∨ ∃ k x t, (A k).Converges U x ∧ Beside (A k) t x ∧
        (∀ {y}, Same (A k).Γ x y → y ∈ (A k).points (sector A b V)) ∧ F.cls (F.near F.z U) (∑ k, poly g (G j k)) = F.cls (F.near F.z U) (poly g (G j k)) ∧
        HasScaleNormBound F Z U (poly g (G j k) - X (F.z * g.1) * frozen U (G j k)) (B * R * exp (-l / 4)) (B * R * (1 / (j + 1))) := by
    have inV := on.mono fun p h => (F.nonneg p).trans_lt h.2
    have sum := sum_cases h.slender h.fit h.one h.apart (dies j) level inV g
    by_cases! e : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
    swap
    · exact .inl ⟨(⟨level.pos, e ·⟩), sum.1 (⟨level.pos, e ·⟩)⟩
    obtain ⟨k, x, i, conv⟩ := e
    obtain ⟨t, beside, -⟩ := ((h.slender k).exists_low (h.fit k) h.one).exists.choose_spec conv i level inV
    have point {y} (same : Same (A k).Γ x y) : y ∈ (A k).points (sector A b V) :=
      (converges_same conv same).mem_points (mem_same (h.fit k) i same) ((on.and inV).mono fun p h => h.2.trans_eq (Set.indicator_of_mem h.1.1 _).symm)
    obtain ⟨y, same, rest⟩ := rest conv i level inV
    obtain ⟨w, present, near⟩ := close j k y (point same)
    exact .inr ⟨k, x, t, conv, beside, point, sum.2 k x i conv, by
      simpa only [pow_zero, mul_one] using rest (g := g) (R := R) (by rwa [pow_zero, mul_one]) present near (.inr ((single k).closed y (point same)))⟩
  have value j {k x t w} {U : Ultrafilter P} (conv : (A k).Converges U x) (beside : Beside (A k) t x) (pos : ∀ᶠ p in U, 0 < F.z p)
      (point : ∀ {y}, Same (A k).Γ x y → y ∈ (A k).points (sector A b V)) (small : w ≤ min ‖b‖ 1 / 8) (on : ∀ᶠ p in U, p ∈ along A b w) :
      ‖F.cls (F.near F.z U) (frozen U (G j k))‖ ≤ (54 * C * w + 1 / (j + 1)) * rate F ^ (m + 1) := by
    have narrow : w ≤ ‖b‖ / 8 := by grw [small, min_le_left]
    obtain ⟨y, same, taylor⟩ := taylor k beside
    replace conv := converges_same conv same; replace beside := beside.same (h.fit k) same
    obtain ⟨r, root, dist⟩ := near_of_converges conv beside.mem (on.mono fun _ h => h k)
    have := (norm_nonneg _).trans dist
    have nd := ((A k).ne beside.mem).2.2
    have ratio : ‖r / detAt y - 1‖ ≤ w * 3 := by grw [div_sub_one nd, norm_div, norm_sub_rev, div_eq_mul_inv, dist, beside.det_le.2]
    replace small : w ≤ 1 / 8 := by grw [small, min_le_right]
    have log := Complex.norm_log_one_add_half_le_self (ratio.trans (by linarith))
    rw [add_sub_cancel] at log
    have size := size_of_taylor taylor (log.trans (by linarith))
    rw [Complex.exp_log (div_ne_zero (by rintro rfl; simpa [ne] using (mem_roots.1 root).symm) nd), mul_div_cancel₀ _ nd, ← eq k y r root (dist.trans narrow)] at size
    obtain ⟨v, present, near⟩ := close j k y (point same)
    exact (hasForm_frozen conv beside.mem pos present).norm_le conv beside.mem pos
      (by simpa [jet] using (size.of_le (show _ ≤ 54 * C * w by grw [log, ratio]; linarith)).sub near.1)
  refine ⟨G, ⟨dies, fun j k x i c root near => eq k x c root near ▸ close j k x i⟩,
    fun w pw small l => ⟨mem, fun N ε pε => (late (a := B * R + c) pε).mono fun j late U i fin level on => ?_⟩, fun ε pε => ?_, fun N ε pε => ?_⟩
  · have narrow : w ≤ ‖b‖ / 8 := by grw [small, min_le_left]
    have li : l ≤ i := le_level level (on.mono fun _ h => h.2.2)
    obtain z | ⟨k, x, t, conv, beside, point, e, rest⟩ := cases j level (on.mono fun p h => ⟨fun k x m a => (h.1 k x m a).imp fun _ => .imp_right (·.trans narrow), h.2.1⟩)
    · grw [norm_long (mem j), z.2, norm_zero]; positivity
    have main := hasScaleNormBound_mul g.2.one pR base.first frozen_mem (value j conv beside level.pos @point small (on.mono fun _ => And.left))
    refine ((sub_add_cancel (poly g (G j k)) _ ▸ rest.add main).congr (poly_mem _ _) (mem j) e N).trans ?_
    rw [mul_left_comm (R * largeScaleNormConstant F Z), ec, add_mul _ _ c, ← add_assoc, add_div, add_div]
    grw [div_le_self (a := 1 / (j + 1) * c) (b := (N + 1 : ℝ)) (by positivity) (by simp), ← late, show -(i : ℝ) ≤ -l by gcongr]
    rw [← sub_nonneg]; ring_nf; positivity
  · have := F.K_pos
    have pr : 0 < linearApproxConst m F := by unfold linearApproxConst; positivity
    obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pε (4 + 4 * (R * linearApproxConst m F))
    obtain ⟨I, L, tail⟩ := (hasDecayingNorms_tail s built pδ).exists
    refine (eventually_atTop.1 ((tail.2 0 δ pδ).and ((computes L δ pδ).and (late (a := 1) pδ)))).imp fun J all i li j lj U l fin level on here => ?_
    have two {k x t G G' v w θ} (conv : (A k).Converges U x) (beside : Beside (A k) t x) (p : (A k).Presents x G v) (q : (A k).Presents x G' w)
        (a : (A k).JetLE x (m + 1) (θ - jet v x) δ) (b : (A k).JetLE x (m + 1) (θ - jet w x) δ) :
        ‖F.cls (F.near F.z U) (poly (m := m + 1) g G) - F.cls (F.near F.z U) (poly (m := m + 1) g G')‖ ≤ (δ + δ) * (R * linearApproxConst m F) := by
      obtain ⟨Λ, norm, -, eq⟩ := base.toSized.exists_linear conv beside.mem fin.1 m
      rw [eq p, eq q, ← Λ.map_sub]; exact norm _ _ ((b.sub a).congr (sub_sub_sub_cancel_left ..).symm le_rfl)
    rw [add_sub_add_comm, map_add]
    refine (norm_add_le_of_le (r₁ := 4 * δ + (δ + δ) * (R * linearApproxConst m F)) (r₂ := (δ + δ) * (R * linearApproxConst m F)) ?_ ((norm_long (sub_mem (mem j) (mem i))).trans ?_)).trans (by linarith)
    · obtain far | lt := le_or_gt L l
      · have deep := level.mono fun p h => h.1.trans_le' (show L * F.z p ≤ _ by have : 0 ≤ F.z p := F.nonneg p; gcongr)
        grw [← sub_sub_sub_cancel_right _ _ (π.upto (E ⊔ 0) I), map_sub, norm_sub_le, (all i li).1 U l fin level deep, (all j lj).1 U l fin level deep, zero_div, ← pr.le]; linarith
      have top n le := (all n le).2.1 U fin ((on.and level).mono fun p h => ⟨h.1.2.le, h.2.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))⟩)
      grw [norm_long (sub_mem (polys j) (polys i)), map_sub]
      obtain z | ⟨k, x, t, conv, beside, -⟩ := cases j level on
      · rw [(top i li).1 z.1, (top j lj).1 z.1, sub_self, norm_zero]; positivity
      obtain ⟨⟨_, _, p, a, e⟩, _, _, q, b, e'⟩ := And.intro ((top j lj).2 k x beside.mem conv) ((top i li).2 k x beside.mem conv)
      grw [e g here, e' g here, two conv beside p q a b]; linarith
    have sum n := sum_cases h.slender h.fit h.one h.apart (dies n) level (on.mono fun p h => (F.nonneg p).trans_lt h.2) g
    obtain z | ⟨k, x, t, conv, beside, point, -⟩ := cases j level on
    · rw [map_sub, z.2, (sum i).1 z.1, sub_self, norm_zero]; positivity
    obtain ⟨y, same, -⟩ := taylor k beside
    obtain ⟨⟨_, p, a⟩, _, q, b⟩ := And.intro (close j k y (point same)) (close i k y (point same))
    rw [map_sub, (sum i).2 k x beside.mem conv, (sum j).2 k x beside.mem conv]
    exact two (converges_same conv same) (beside.same (h.fit k) same) p q (a.congr rfl ((one_mul _).ge.trans (all j lj).2.2)) (b.congr rfl ((one_mul _).ge.trans (all i li).2.2))
  obtain ⟨L₁, deep⟩ := multiple _ (show 0 < ε / 3 by positivity)
  obtain ⟨L, big, tiny⟩ := ((eventually_ge_atTop L₁).and (((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const four_pos)).const_mul
    (B * R)).eventually_le_const (u := ε / 3) (by rw [mul_zero]; positivity))).exists
  obtain ⟨n, error⟩ := (late (a := 2 * (R * linearApproxConst m F)) pε).exists
  filter_upwards [deep N, computes L (1 / (n + 1)) (by positivity), late (a := B * R) (show 0 < ε / 3 by positivity), eventually_ge_atTop n]
    with j deep computes late nj U i fin level on here
  replace cases := cases j level (on.mono fun _ h => ⟨fun k x m a => (h.1 k x m a).imp fun _ => .imp_right (·.trans (by grw [min_le_left])), h.2⟩)
  have bound {k x t Q} (conv : (A k).Converges U x) (beside : Beside (A k) t x) (point : ∀ {y}, Same (A k).Γ x y → y ∈ (A k).points (sector A b V))
      (le : ‖F.cls (F.near F.z U) Q‖ ≤ |a| + S) : ‖F.cls (F.near F.z U) (Q + frozen U (G j k))‖ ≤ B * R + c * (54 * C) + B' := le_add_of_nonneg_of_le (by positivity) <| by
    grw [map_add, norm_add_le, le, value j conv beside fin.1 @point le_rfl (on.mono fun _ => And.left), min_le_right, eB, div_le_one_of_le₀ (a := 1) (b := (j + 1 : ℝ)) (by simp) (by positivity)]
    gcongr _ + (?_ + _) * _; linarith
  obtain far | lt := le_or_gt L i
  · obtain ⟨Q, m, le, deep⟩ := deep U i (big.trans far) fin level
    obtain z | ⟨k, x, t, conv, beside, point, e, rest⟩ := cases
    · refine ⟨Q, m, le.trans (by rw [eB, ← sub_nonneg]; ring_nf; positivity), ?_⟩
      grw [add_sub_right_comm, map_add, norm_add_le, deep, norm_long (mem j), z.2, norm_zero]; linarith
    refine ⟨_, add_mem m frozen_mem, bound conv beside @point (le_add_of_nonneg_of_le (abs_nonneg a) le), ?_⟩
    grw [mul_add, add_sub_add_comm, map_add, norm_add_le, deep, rest.congr (sub_mem (poly_mem _ _) (mul_mem (X_mem g.2.one) frozen_mem))
      (sub_mem (mem j) (mul_mem (X_mem s.tame) (frozen_mem (U := U) (G := G j k)))) (by simp only [map_sub, map_mul (F.cls _), e, Near.Arch.cls_congr here g.2.one s.tame]) N,
      div_le_self (a := B * R * exp _) (b := (N + 1 : ℝ)) (by positivity) (by simp), show -(i : ℝ) ≤ -L by gcongr, neg_div]
    dsimp at tiny; linarith
  replace computes := computes U fin ((on.and level).mono fun p h => ⟨h.1.2.le, h.2.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))⟩)
  obtain z | ⟨k, x, t, conv, beside, point, e, -⟩ := cases
  · exact ⟨0, zero_mem _, by rw [map_zero, norm_zero]; positivity, by
      grw [mul_zero, sub_zero, norm_long (add_mem (polys j) (mem j)), map_add, z.2, computes.1 z.1, add_zero, norm_zero]; positivity⟩
  obtain ⟨y, same, -⟩ := taylor k beside
  have near := converges_same conv same; have inΩ := (beside.same (h.fit k) same).mem
  obtain ⟨Θ, u, form, size, le⟩ := values (1 / (n + 1)) (by positivity) level (on.mono fun p h => by have : 0 ≤ F.z p := F.nonneg p; linarith [h.2]) inΩ near
  refine ⟨_, add_mem form.mem frozen_mem, bound conv beside @point (le_add_of_le_of_nonneg (le.trans (le_abs_self a)) pS),
    (norm_long (sub_mem (add_mem (polys j) (mem j)) (mul_mem (X_mem s.tame) (add_mem form.mem frozen_mem)))).trans ?_⟩
  obtain ⟨_, v, p₁, l₁, e₁⟩ := computes.2 k y inΩ near
  obtain ⟨w, p₂, l₂⟩ := close j k y (point same)
  obtain ⟨Λ, norm, prod, eq⟩ := base.toSized.exists_linear near inΩ fin.1 m
  replace prod := prod (f := 1) (h := 1) (form.add (hasForm_frozen near inΩ fin.1 p₂)) (.of_forall fun _ _ _ => rfl)
  rw [one_times, mul_one, ← co_apply, Near.Arch.cls_congr here g.2.one s.tame] at prod
  have sum := (Norm.Atlas.jetLE_zero.sub (l₁.add l₂)).congr rfl (d := 2 * (1 / (n + 1))) (by grw [← nj]; linarith)
  rw [map_sub, map_add, map_mul, e, e₁ g here, eq p₁, eq p₂, ← Λ.map_add,
    show jet v y + jet w y = (u + w y, 0) + ((ω k y).1 - u - (ω k y - jet v y).1, (0 - (ω k y - jet v y + (θ k y - jet w y))).2) from
      Prod.ext (by simp [jet]; abel) (by simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_zero, (single k).closed y (point same)]; abel), Λ.map_add, prod, add_sub_cancel_left]
  refine (norm (_, _) _ ⟨(size.sub l₁.1).of_le (two_mul _).ge, sum.2, sum.3, sum.4⟩).trans (le_trans ?_ error)
  rw [← linearApproxConst]; linarith

end FormsAsCovers.Summit.Exact
