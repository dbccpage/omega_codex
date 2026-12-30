import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PatchDecomposition

namespace FormsAsCovers.Infinity.True

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)
open Grand.Limit (Divisors IsConvex)
open Capelli (Mat)
open Polar (pol convex_divisor_aux_of_bounded)

variable {P ι : Type} [Fintype ι] {Y : Space P} {m l q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W : P → ℝ} {U : Ultrafilter P} {π : Patches P} {y₀ η B ε : ℝ}
  {G G' : List (Term F (m + 1))}

structure IsGreen (Z : Y.Convex) (W : P → ℝ) (π : Patches P) (q : ℕ) (B ε : ℝ) (l : ℕ) (U : Ultrafilter P) (G : List (Term F (m + 1))) : Prop where
  bound : ‖F.cls (F.near F.z U) (frozen U G)‖ ≤ B
  rest {g : F.coords} {R : ℝ} (N : ℕ) : OnBase Z g R →
    ‖(long N F Z).cls (F.near F.z U) (poly g G - X (F.z * g.1) * frozen U G)‖ ≤ R * (B / (l + 2) ^ q) * (1 / (N + 1) + ε)
  close : B ≤ l → ∃ s : ℕ → ℝ, (∀ i, |s i| ≤ 1) ∧ (∀ i < l, Tight F W U π i (s i) ((l + 2) ^ q)⁻¹) ∧
    ‖F.cls (F.near F.z U) (frozen U G - ∑ i ∈ range l, (π.c i * s i) • π.Θ i)‖ ≤ B / (l + 2) ^ q

variable (F Z τ V W π m) in
structure Pointwise (Φ : Ultrafilter P → ℝ → List (Term F (m + 1)) → Prop) : Prop where
  green (q : ℕ) : ∃ B > 0, ∀ L : ℕ, ∀ ε > 0, ∃ G, ∀ l < L, ∀ U, Level F W l U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → IsGreen Z W π q B ε l U G ∧ Φ U ε G
  decay (i q : ℕ) : ∀ᶠ l in atTop, ∀ U, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, 0 < π.G i p) → ‖F.cls (F.near F.z U) (π.Θ i)‖ ≤ 1 / (l + 2) ^ q

theorem eventually_inv (p : 0 < ε) : ∀ᶠ l : ℕ in atTop, 1 / (l + 2) ^ 1 ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun _ h => by grw [pow_one, ← one_le_two, h]

theorem Pointwise.edge {Φ} (h : Pointwise m F Z τ V W π Φ) (i : ℕ) (ε) (p : ε > 0) :
    ∀ᶠ l in atTop, ∀ U, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, 0 < π.G i p) → ‖F.cls (F.near F.z U) (π.Θ i)‖ ≤ ε :=
  ((h.decay i 1).and (eventually_inv p)).mono fun _ h U a b c => (h.1 U a b c).trans h.2

def Follows {n} (A : ι → Norm.Atlas n F.toFibre) (ω : ι → Point n → Jet n) (U : Ultrafilter P) (ε : ℝ) (G : List (Term F (m + 1))) : Prop :=
  ((∀ k, (A k).Escapes F.z U) → ∀ g, F.cls (F.near F.z U) (poly g G) = 0) ∧
  ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ (G' : List (Term F (m + 1))) (w : _), (A k).Presents x G' w ∧ (A k).JetLE x (m + 1) (ω k x - jet w x) ε ∧
    ∀ g, F.cls (F.near F.z U) (poly g G) = F.cls (F.near F.z U) (poly g G')

variable (F π q) in
structure Rapid : Prop where
  tube (i : ℕ) : 0 ≤ π.e i
  bounded (i : ℕ) : Bounded F (π.Θ i) ((i + 2) ^ q)
  summable (q : ℕ) : Summable fun i : ℕ => |π.c i| * (i + 2) ^ q

theorem Rapid.exists_sum (h : Rapid q F π) (k : ℕ) : ∃ S ≥ 0, ∀ s : Finset ℕ, ∑ i ∈ s, |π.c i| * (i + 2) ^ k ≤ S :=
  ⟨_, tsum_nonneg fun _ => by positivity, fun s => (h.summable k).sum_le_tsum s fun _ _ => by positivity⟩

theorem dead (on : ∀ᶠ p in U, 0 < F.z p) (h : ∀ a ∈ G, a.f.1 =ᶠ[F.near F.z U] 0) : frozen U G = 0 ∧ ∀ g, F.cls (F.near F.z U) (poly g G) = 0 := by
  refine ⟨List.sum_eq_zero (List.forall_mem_map.2 fun a i => ?_), fun g => (cls_poly ..).trans (List.sum_eq_zero (List.forall_mem_map.2 fun a i => ?_))⟩
  · rw [tendsto_nhds_unique (((tendsto_value U _).congr' (h a i)).mono_left (le_near on)) tendsto_const_nhds]; exact zero_smul ℝ _
  · rw [co_congr (g := 0) ((h a i).mono fun p e => by simp [e]), map_zero, zero_mul]

theorem IsGreen.congr (h : IsGreen Z W π q B ε l U G) (e : frozen U G' = frozen U G) (k : ∀ g, F.cls (F.near F.z U) (poly g G') = F.cls (F.near F.z U) (poly g G)) :
    IsGreen Z W π q B ε l U G' :=
  ⟨e ▸ h.1, fun {g R} N b => by rw [e, map_sub, cls_long (poly_mem _ _) (poly_mem _ _) (k g), ← map_sub]; exact h.2 N b, e ▸ h.3⟩

variable [Divisors P] (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (one : y₀ ≤ 1) (dV : V ∈ Y.Div) (rapid : Rapid q F π)
include hY one dV rapid

set_option maxHeartbeats 400000 in
theorem eventually_green {A : Norm.Atlas (m + 2) F.toFibre} {f ω b C} (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (narrow : IsNarrow A Z.1)
    (shape : IsShape y₀ A f ω b) (real : ∀ x ∈ A.Ω, HasForm A x (m + 1) 0 (Complex.I • thomForm x))
    (covers : ∀ x ∈ A.points V, ∃ h : ℕ → Mat _ → ℝ, HasSum (fun i => π.c i * h i x.1) (f x.1).re ∧ ∀ i, Covers A V W π C x i (h i)) (k : ℕ) :
    ∀ᶠ B in atTop, ∀ L : ℕ, ∀ ε > 0, ∃ G : List (Term F (m + 1)), (∀ a ∈ G, A.Vanishes a.f) ∧
      ∀ l < L, ∀ U, Level F W l U → (∀ᶠ p in U, F.z p ≤ 2 * V p) → ∀ x ∈ A.Ω, A.Converges U x →
        (∃ w, A.Presents x G w ∧ A.JetLE x (m + 1) (ω x - jet w x) ε) ∧ IsGreen Z W π k B ε l U G := by
  obtain ⟨a, low, pa⟩ := ((h.exists_low fit one).and (eventually_ne_atTop 0)).exists
  obtain ⟨l₀, late⟩ := eventually_atTop.1 ((eventually_tight hY h fit one shape dV rapid.tube real rapid.summable covers k).and (eventually_exp (a * b + k) one_pos))
  obtain ⟨E, pE, rest⟩ := exists_rest (n := m + 2) m F Z
  obtain ⟨S, pS, total⟩ := rapid.exists_sum q
  have := rate_pos (F := F)
  have two (l : ℕ) : (2 : ℝ) ≤ (l + 2) ^ a := le_trans (by simp) (le_self_pow₀ (by linarith [l.cast_nonneg (α := ℝ)]) pa)
  have pow (l k : ℕ) : (1 : ℝ) ≤ (l + 2) ^ k := one_le_pow₀ (by linarith [l.cast_nonneg (α := ℝ)])
  filter_upwards [eventually_ge_atTop (l₀ : ℝ), eventually_ge_atTop (rate F ^ (m + 1) + 1 + S), eventually_ge_atTop ((((l₀ + 2 : ℝ) ^ a) ^ b + 1) * rate F ^ (m + 1)),
    eventually_ge_atTop (E * (l₀ + 2) ^ (a * b + k))] with B b₀ b₁ b₂ b₃ L ε pε
  have lim := shape.limit (Z := V ⊓ ((L + 1 : ℝ) • F.z - W)) (pow (L + 1) a) fun x i => by
    obtain ⟨U, conv, on⟩ := exists_converges i
    obtain ⟨l, -, lt, level⟩ := exists_level (F := F) (W := W) (l := 0) (L := L + 1) (on.mono fun p q =>
      ⟨by simpa using (lt_min_iff.1 q).1.trans_le (h.le p), by simpa using (lt_min_iff.1 q).2.le⟩)
    obtain ⟨t, beside, -, small, low⟩ := low conv i.1 level (on.mono fun p q => (lt_min_iff.1 q).1)
    exact ⟨⟨t, beside⟩, small, low.trans' (by gcongr)⟩
  obtain ⟨w, piece, close⟩ := lim (min ε 1 / (L + 2) ^ k) (by positivity)
  obtain ⟨G, vanish, present⟩ := piece.exists_green
  refine ⟨G, vanish, fun l lt U level on x mem conv => ?_⟩
  have inV : ∀ᶠ p in U, 0 < V p := (on.and level.pos).mono fun _ h => by linarith
  replace close (y) (i : y ∈ A.Ω) (conv : A.Converges U y) := (close y (conv.mem_points i ((inV.and level).mono fun p h => lt_min h.1 (by
    have : (l + 1 : ℝ) ≤ L := mod_cast lt
    dsimp; nlinarith)))).congr rfl (d := min ε 1 / (l + 2) ^ k) (by gcongr)
  have approx : Approx U A ω (frozen U G) (1 / (l + 2) ^ k) := fun y i conv =>
    ⟨_, hasForm_frozen conv i level.pos (present y), (close y i conv).val.of_le (by grw [min_le_right])⟩
  obtain ⟨t, beside, small, -, low⟩ := low conv mem level inV
  obtain ⟨y, same, -, good, -⟩ := shape.good beside (two l) low
  have conv' := converges_same conv same
  replace beside := beside.same fit same
  have pt := beside.pos
  refine ⟨⟨w, present x, (close x mem conv).congr rfl (by grw [min_le_left, ← pow, div_one])⟩, ?_, fun {g R} N base => ?_, fun le => ((late l (mod_cast b₀.trans le)).1 conv mem level on).imp fun s => .imp_right <| .imp_right fun h =>
    (h approx).trans (by grw [← b₁, ← show 0 ≤ S from pS]; apply le_of_eq; ring)⟩
  · obtain le | le := le_total l l₀
    · obtain ⟨v, form, size⟩ := approx y beside.mem conv'
      exact (form.norm_le conv' beside.mem level.pos (sub_sub_cancel (ω y).1 v ▸ good.value.sub size)).trans (by grw [← b₂, ← pow l k, div_one, le])
    obtain ⟨s, ls, -, h⟩ := (late l le).1 conv mem level on
    have := norm_add_le_of_le (h approx) ((norm_sum_le_of_le (f := fun i => F.cls (F.near F.z U) ((π.c i * s i) • π.Θ i)) (range l) fun i _ => by
      grw [map_smul, norm_smul, (rapid.bounded i).cls, Real.norm_eq_abs, abs_mul, ls, mul_one]).trans (total _))
    rw [← map_sum, ← map_add, sub_add_cancel] at this
    grw [this, ← pow l k, ← b₁]; simp
  obtain ⟨v, factor, size⟩ := good.factor
  have := base.pos
  have decay : t ^ 7 * ((l + 2) ^ a) ^ b ≤ (l₀ + 2) ^ (a * b + k) / (l + 2) ^ k := by
    grw [le_div_iff₀ (by positivity), pow_le_of_le_one pt.le beside.one (by simp), mul_assoc, ← pow_mul, ← pow_add]
    obtain le | le := le_total l l₀
    · grw [beside.one, le, one_mul]
    · grw [small, mul_comm, (late l le).2, ← pow]
  refine (rest conv' beside.mem level.pos base (pow_pos pt 7) (pow_le_one₀ pt.le beside.one) beside.det_le.1 beside.det_le.2
    (by simpa only [← pow_mul] using narrow y beside.mem beside.det t pt beside.eq) (present y) (close y beside.mem conv') factor size N).trans ?_
  grw [decay, min_le_left, ← b₃]; nth_grw 1 [le_mul_of_one_le_left pε.le (pow l₀ (a * b + k))]; apply le_of_eq; ring

theorem IsFibreComponentAtlas.pointwise {A : ι → Norm.Atlas (m + 2) F.toFibre} {f} {ω : ι → _} (tubed : IsFibreComponentAtlas A τ V W π f) (h : ∀ j, IsSlender (A j).At F.z τ V W y₀ η) (fit : ∀ j, Fit (A j) y₀)
    (narrow : ∀ j, IsNarrow (A j) Z.1) (shape : ∀ j, ∃ b, IsShape y₀ (A j) (f j) (ω j) b)
    (real : ∀ j, ∀ x ∈ (A j).Ω, HasForm (A j) x (m + 1) 0 (Complex.I • thomForm x)) : Pointwise m F Z τ V W π (Follows A ω) := by
  refine ⟨fun k => ?_, fun i k => ?_⟩
  · obtain ⟨C, covers⟩ := tubed.covers
    choose b shape using shape
    obtain ⟨B, pB, all⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j =>
      eventually_green hY one dV rapid (h j) (fit j) (narrow j) (shape j) (real j) (covers j) k)).exists
    refine ⟨B, pB, fun L ε pε => ?_⟩
    choose G vanish green using (all · L ε pε)
    have sum (φ : Term F (m + 1) → Tests.Poly P) : ((univ.toList.flatMap G).map φ).sum = ∑ j, ((G j).map φ).sum := by
      simp [List.flatMap_def, List.sum_flatten]
    refine ⟨univ.toList.flatMap G, fun l lt U level on => ?_⟩
    have off (j) (h : ∀ x ∈ (A j).Ω, ¬(A j).Converges U x) := dead level.pos fun a i => vanish j a i U ⟨level.pos, h⟩
    by_cases! e : ∃ j, ∃ x ∈ (A j).Ω, (A j).Converges U x
    · obtain ⟨j, x, mem, conv⟩ := e
      have only (i y) (m : y ∈ (A i).Ω) (c : (A i).Converges U y) : i = j :=
        let ⟨_, ⟨_, u, a⟩, _, v, b⟩ := ((c _ ((A i).isOpen.mem_nhds m)).and (conv _ ((A j).isOpen.mem_nhds mem))).exists; tubed.apart a b u v
      replace off (i) (ne : i ≠ j) := off i fun y m c => ne (only i y m c)
      have same (g) : F.cls (F.near F.z U) (poly g (univ.toList.flatMap G)) = F.cls (F.near F.z U) (poly g (G j)) := by
        rw [poly, sum, map_sum]; exact Fintype.sum_eq_single j fun i ne => (off i ne).2 g
      refine ⟨(green j l lt U level on x mem conv).2.congr ((sum _).trans (Fintype.sum_eq_single j fun i ne => (off i ne).1)) same,
        fun e => ((e j).2 x mem conv).elim, fun i y m c => ?_⟩
      obtain rfl := only i y m c
      exact ⟨G i, (green i l lt U level on y m c).1.imp fun _ h => ⟨h.1, h.2, same⟩⟩
    have zero (g) : F.cls (F.near F.z U) (poly g (univ.toList.flatMap G)) = 0 := by rw [poly, sum, map_sum]; exact sum_eq_zero fun j _ => (off j (e j)).2 g
    exact ⟨IsGreen.congr (G := []) ⟨by simpa [frozen] using pB.le, fun N b => by have := b.pos; simp [frozen, poly]; positivity,
      fun _ => ⟨0, by simp, fun i _ => tight_off (tubed.escape i U ⟨level.pos, l + 2, level.mono fun p h => by push_cast; linarith⟩ on
        fun j => ⟨(on.and level.pos).mono fun _ h => by linarith, e j⟩) (by positivity), by simp [frozen]; positivity⟩⟩
      ((sum _).trans (sum_eq_zero fun j _ => (off j (e j)).1)) fun g => (zero g).trans (map_zero _).symm, fun _ => zero, fun j x i c => (e j x i c).elim⟩
  obtain ⟨C, edge⟩ := tubed.edge i
  choose e thom using fun j => (fit j).exists_thom
  have := rate_pos (F := F)
  obtain ⟨c, size⟩ := pol fun L => ((m + 2 : ℕ) ^ 2 + 3) * max 1 C * (1 + (1 * 9) ^ 2) * (3 * L)
  obtain ⟨r, r₁, r₂⟩ := ((convex_divisor_aux_of_bounded fun _ => C).and (eventually_all.2 fun j => convex_divisor_aux_of_bounded fun L => (L ^ c) ^ e j * (1 + (L ^ c) ^ e j) * rate F ^ (m + 1))).exists
  filter_upwards [eventually_exp r one_pos, eventually_exp (r + k) one_pos] with l s₁ s₂ U fin level on
  obtain ⟨j, x, mem, conv, form, low, up, p, g, inv⟩ := edge U l fin (on.and level)
  obtain ⟨t, b, lt, -⟩ := (h j).beside (fit j) one conv mem level ((h j).y_pos (fit j) conv mem level fin)
  have two : (2 : ℝ) ≤ l + 2 := by simp
  have pt := b.pos; have := Thom.rho_nonneg x; have := (norm_nonneg _).trans g
  have pow (k : ℕ) {a : ℝ} (e : a = k * (-l / 2)) : a.exp = Real.exp (-l / 2) ^ k := e ▸ Real.exp_nat_mul ..
  rw [pow 4 (by ring)] at low; rw [pow 2 (by ring)] at up
  replace s₁ : C * Real.exp (-l / 2) ≤ 1 := by grw [← s₁, ← r₁ _ two]
  replace up : Thom.rho x ≤ Real.exp (-l / 2) := by grw [up, sq, ← mul_assoc, s₁, one_mul]
  replace low : Real.exp (-l / 2) ^ 5 ≤ Thom.rho x := by grw [pow_succ, low, mul_right_comm, s₁, one_mul]
  have ρ := up.trans (Real.exp_le_one_iff.2 (by linarith))
  have bounds := (bounds_of (L := 3 * (l + 2)) b.inDom p (le_max_left 1 C) (le_max_of_le_right g) (fun a b => le_max_of_le_right (inv a b)) (by linarith)
    (low.trans' (by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith))).mono (T := (l + 2) ^ c) (by grw [Thom.bulk_le b.inDom (b.size_le p) ρ, size _ two])
  refine (form.norm_le conv mem level.pos ((thom j b bounds p ρ).2 (by grw [← low, ← lt]; exact pow_le_pow_of_le_one pt.le b.one (by simp)))).trans ?_
  refine (le_div_iff₀ (by positivity)).2 (s₂.trans' ?_)
  grw [up, lt, pow_add _ r, ← r₂ j _ two, Nat.add_one_sub_one]; apply le_of_eq; ring

end FormsAsCovers.Infinity.True
