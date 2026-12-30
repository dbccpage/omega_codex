import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.NonresonantCuspForms

namespace FormsAsCovers.Infinity.True

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {k m : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V V₀ W D C Γ : P → ℝ} {L : ℕ} {U : Ultrafilter P} {ζ ξ : ℕ → Tests.Poly P}
  {y₀ η a c R R' : ℝ} {g g' : F.coords} {b : ℂ}

theorem IsSlender.inside {A : Norm.Atlas k F.toFibre} (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (py : 0 < y₀) : Thom.Inside A y₀ V := by
  obtain ⟨C, wide⟩ := h.wide
  refine ⟨2 + Real.exp 1 + Real.exp 1 + y₀ / 2, y₀ / 2, by positivity, half_lt_self py, fun x mem => ?_⟩
  obtain ⟨U, conv, on⟩ := exists_converges mem
  replace wide {p} (on : 0 < V p) y (m : y ∈ A.Ω) a := wide p y a (A.ne m).2.2 (fit.small m) (on.trans_le (h.le p))
  have det := norm_pos_iff.2 (A.ne mem.1).2.2
  have y : ‖yAt x‖ ≤ y₀ / 2 := mem_of_converges conv mem.1 (continuousAt_y mem.1) isClosed_Iic <| on.mono fun p on y m a => (wide on y m a).2.1.trans <|
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith [div_nonneg (on.le.trans (h.le p)) (show 0 ≤ F.z p from F.nonneg p)]))
  have d : |‖detAt x‖.log| ≤ 1 := mem_of_converges (S := Set.Iic 1) conv mem.1 (Polar.continuous_det.continuousAt.norm.log det.ne').abs (isClosed_Iic (a := 1)) <|
    on.mono fun p on y m a => (wide on y m a).1
  rw [abs_le] at d
  exact ⟨y, by linarith [(Real.log_le_iff_le_exp det).1 d.2, (Real.log_le_iff_le_exp (y := 1) (inv_pos.2 det)).1 (by rw [Real.log_inv]; exact neg_le.1 d.1)]⟩

namespace Single

variable (F τ W C L U) in
structure Spot : Prop where
  fin : IsFinite F τ U
  level : ∃ l < L, Level F W l U
  on : ∀ᶠ p in U, 0 < C p

theorem Spot.mono (h : Spot F τ W C L U) (le : C ≤ V) : Spot F τ W V L U := { h with on := h.on.mono fun p l => l.trans_le (le p) }

variable (F Z τ W C L ξ a) in
structure Tends : Prop where
  mem (i : ℕ) : ξ i ∈ F.polys
  slim : ∀ ε > 0, ∀ᶠ i in atTop, ∀ U, Spot F τ W C L U → HasScaleNormBound F Z U (ξ i) a ε

theorem Tends.of_mul (mem : ∀ i, ξ i ∈ F.polys) (K : ℝ) (h : ∀ ε > 0, ∀ᶠ i in atTop, ∀ U, Spot F τ W C L U → HasScaleNormBound F Z U (ξ i) a (ε * K)) : Tends F Z τ W C L ξ a :=
  ⟨mem, fun _ p => let ⟨ε, pε, lt⟩ := exists_pos_mul_lt p K; (h ε pε).mono fun _ h U s => (h U s).mono le_rfl (by linarith)⟩

theorem Tends.of_norm (mem : ∀ i, ξ i ∈ F.polys) (K : ℝ) (h : ∀ ε > 0, ∀ᶠ i in atTop, ∀ U, Spot F τ W C L U → ‖F.cls (F.near F.z U) (ξ i)‖ ≤ ε * K) :
    Tends F Z τ W C L ξ 0 := .of_mul mem K fun ε p => (h ε p).mono fun i h U s => slim_of_norm_cls_le (mem i) (h U s)

theorem norm_co_le (h : Sized g R) (l) : ‖F.co l g‖ ≤ R * F.K := norm_X_le g.2.one h.pos ⟨_, univ_mem, on_of_mem h.one.1⟩ ⟨_, univ_mem, on_of_mem h.one.2⟩

noncomputable def roots (b : ℂ) : Finset ℂ := Polynomial.nthRootsFinset 4 (b ^ 4)

@[simp] theorem mem_roots {c} : c ∈ roots b ↔ c ^ 4 = b ^ 4 := by simp [roots]

theorem roots_apart : ∀ c ∈ roots b, ∀ d ∈ roots b, ‖c - d‖ ≤ 4 * (‖b‖ / 8) → c = d := fun c i d j le => by
  rw [mem_roots] at i j
  have e : ‖d‖ = ‖b‖ := by simpa using congrArg norm j
  obtain ⟨u, big, rfl⟩ | same : (∃ u : ℂ, 1 ≤ |(u - 1).re| ∧ c = u * d) ∨ c = d := by
    have : (c - d) * ((c - -1 * d) * ((c - .I * d) * (c - -.I * d))) = 0 := by linear_combination i - j - (c ^ 2 - d ^ 2) * d ^ 2 * Complex.I_sq
    simp only [mul_eq_zero, sub_eq_zero] at this
    refine this.symm.imp_left ?_; rintro (e | e | e) <;> exact ⟨_, by norm_num, e⟩
  swap; · exact same
  rw [← sub_one_mul, norm_mul, ← e] at le
  rw [norm_le_zero_iff.1 (show ‖d‖ ≤ 0 by nlinarith [Complex.abs_re_le_norm (u - 1), norm_nonneg d]), mul_zero]

variable (A : ι → Norm.Atlas (m + 2) F.toFibre) {ω : ι → Point (m + 2) → Jet (m + 2)} {Δ : ι → ℂ → Point (m + 2) → Jet (m + 2)} {G : ℕ → List (Term F (m + 1))}

variable (Z τ V W y₀ η) in
structure Charted : Prop where
  slender (k : ι) : IsSlender (A k).At F.z τ V W y₀ η
  fit (k : ι) : Fit (A k) y₀
  one : y₀ ≤ 1
  narrow (k : ι) : IsNarrow (A k) Z.1
  apart {j k : ι} {p x y} : (A j).At p x → (A k).At p y → x ∈ (A j).Ω → y ∈ (A k).Ω → j = k
  unique {k : ι} {p x y} : (A k).At p x → (A k).At p y → detAt y = detAt x

noncomputable def sector (b : ℂ) (V : P → ℝ) : P → ℝ := {p | ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∃ c ∈ roots b, ‖detAt x - c‖ ≤ ‖b‖ / 8}.indicator V

def Lives (b : ℂ) (Γ : P → ℝ) : Prop := ∀ k p, ∀ x ∈ (A k).Ω, (A k).At p x → Γ p ≠ 0 → ∃ c, c ^ 4 = b ^ 4 ∧ ‖detAt x - c‖ ≤ ‖b‖ / 16

variable (Z τ V₀ W ω Δ b G) in
structure IsSeries : Prop where
  bound {g : F.coords} {R : ℝ} : OnBase Z g R → Lives A b (F.z * g.1) → ∃ B ≥ 0, ∀ L, Tends F Z τ W V₀ L (poly g <| G ·) B
  frozen (L : ℕ) : ∀ ε > 0, ∀ᶠ i in atTop, ∀ U, Spot F τ W V₀ L U → ((∀ k, (A k).Escapes F.z U) → ∀ g, F.cls (F.near F.z U) (poly g (G i)) = 0) ∧
    ∀ k, ∀ x ∈ (A k).Ω, (A k).Converges U x → ∃ Θ v, HasForm (A k) x (m + 1) Θ v ∧
      (∀ c, c ^ 4 = b ^ 4 → ‖detAt x - c‖ < ‖b‖ / 8 → Size ((A k).short x) (2 * (m + 1)) (v - (ω k x + Δ k c x).1) ε) ∧
      ∀ {g R}, Sized g R → Lives A b (F.z * g.1) ∨ (∀ᶠ p in U, 0 < sector A b V₀ p) →
        ‖F.cls (F.near F.z U) (poly g (G i)) - F.co (F.near F.z U) g * F.cls (F.near F.z U) Θ‖ ≤ ε * (R * linearApproxConst m F)

variable {A}

theorem IsSeries.factor (h : IsSeries Z τ V₀ W b A ω Δ G) (L) {ε} (p : 0 < ε) : ∀ᶠ i in atTop, ∀ U, Spot F τ W V₀ L U → ∃ Θ, ∀ {g R}, Sized g R →
    Lives A b (F.z * g.1) ∨ (∀ᶠ p in U, 0 < sector A b V₀ p) → ‖F.cls (F.near F.z U) (poly g (G i)) - F.co (F.near F.z U) g * Θ‖ ≤ ε * (R * linearApproxConst m F) := by
  filter_upwards [h.frozen L ε p] with i h U spot
  by_cases! conv : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
  · obtain ⟨k, x, mem, conv⟩ := conv
    obtain ⟨_, _, -, -, le⟩ := (h U spot).2 k x mem conv
    exact ⟨_, le⟩
  exact ⟨0, fun s _ => by have := s.pos; have := linearApproxConst_pos (F := F) (m := m); rw [(h U spot).1 (⟨spot.fin.1, conv ·⟩), mul_zero, sub_zero, norm_zero]; positivity⟩

theorem IsSeries.cross (h : IsSeries Z τ V₀ W b A ω Δ G) (s : Sized g R) (s' : Sized g' R') (lives : Lives A b (F.z * g.1)) (L) {ε} (p : 0 < ε) : ∀ᶠ i in atTop, ∀ U,
    Spot F τ W V₀ L U → Lives A b (F.z * g'.1) ∨ (∀ᶠ p in U, 0 < sector A b V₀ p) →
      ‖F.cls (F.near F.z U) (X (F.z * g'.1) * poly g (G i) - X (F.z * g.1) * poly g' (G i))‖ ≤ ε * (2 * R * R' * F.K * linearApproxConst m F) := by
  filter_upwards [h.factor L p] with i h U spot on
  obtain ⟨Θ, le⟩ := h U spot
  convert norm_sub_le_of_le (norm_mul_le_of_le (norm_co_le s' _) (le s (.inl lives))) (norm_mul_le_of_le (norm_co_le s _) (le s' on)) using 1
  · simp only [map_sub, map_mul, co_apply]; congr 1; ring
  ring

set_option maxHeartbeats 800000 in
theorem Charted.exists_series [Fintype ι] {π} {f : ι → _} (h : Charted Z τ V W y₀ η A) (py : 0 < y₀) (below : V₀ + F.z ≤ V) (pt : Pointwise m F Z τ V W π (Follows A ω))
    (computes : Computes m A τ V W D ω ζ) (shape : ∀ k, ∃ e, IsShape y₀ (A k) (f k) (ω k) e) (base : OnBase Z g R)
    (parts : ∀ k {S}, Thom.Inside (A k) y₀ S → ∀ c ≠ 0, IsPart (A k) S (ω k) (Δ k c) c) (ne : b ≠ 0) :
    ∃ B ξ G, IsShifted Z τ W D (sector A b V₀) g ζ A (roots b) B ξ ∧ IsSeries Z τ V₀ W b A ω Δ G ∧
      ∀ L, ∀ ε > 0, ∀ᶠ i in atTop, ∀ U, Spot F τ W V₀ L U → F.z * g.1 =ᶠ[F.near F.z U] D → ‖F.cls (F.near F.z U) (poly g (G i) - (ζ i + ξ i))‖ ≤ (ε + ε) * (R * linearApproxConst m F) := by
  have pb := norm_pos_iff.2 ne
  have sub {p} (on : 0 < sector A b V₀ p) := have m := Set.mem_of_indicator_ne_zero on.ne'; And.intro m (on.trans_eq (Set.indicator_of_mem m _))
  have deep {p} (on : 0 < V₀ p) : F.z p ≤ V p ∧ F.z p ≤ 2 * V p ∧ 0 < V p := by
    have : 0 ≤ F.z p := F.nonneg p; have : V₀ p + F.z p ≤ V p := below p
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  choose θ single eq using fun k => exists_joined (Δ := Δ k) (s := roots b) (fun c m => parts k (S := sector A b V₀) (((h.slender k).inside (h.fit k) py).imp fun _ => .imp fun _ i =>
    ⟨i.1, i.2.1, fun x m => i.2.2 x ⟨m.1, closure_mono (fun _ => .imp fun _ => .imp_left fun on => (deep (sub on).2).2.2) m.2⟩⟩) c (by rintro rfl; simpa [ne] using (mem_roots.1 m).symm))
    (central_of_slender (h.slender k) (h.fit k) h.one fun _ on => (deep (sub on).2).2.2)
    (by positivity) roots_apart fun x mem => let ⟨U, conv, on⟩ := exists_converges (F := F) mem; near_of_converges conv mem.1 (on.mono fun p on => (sub on).1 k)
  obtain ⟨B, G, choice, shifted⟩ := exists_shifted single (fun p on => (deep (sub on).2).1) h.slender h.fit h.one h.narrow shape base computes h.apart
  obtain ⟨B₀, p₀, green⟩ := pt.green 0
  choose G₀ green using fun i : ℕ => green i (1 / (i + 1)) (by positivity)
  have late (L : ℕ) {ε : ℝ} (p : 0 < ε) := (eventually_ge_atTop L).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)
  have total g i : poly g (G₀ i ++ univ.toList.flatMap (G i)) = poly g (G₀ i) + ∑ k, poly g (G i k) := by simp [poly, List.flatMap_def, List.sum_flatten]
  have sum i {l U} (level : Level F W l U) (on : ∀ᶠ p in U, 0 < V₀ p) := sum_cases h.slender h.fit h.one h.apart (choice.dies i) level (on.mono fun _ on => (deep on).2.2)
  have split {U : Ultrafilter P} {k x} (mem : x ∈ (A k).Ω) (conv : (A k).Converges U x) (on : ∀ᶠ p in U, 0 < V₀ p) : (∀ᶠ p in U, 0 < sector A b V₀ p) ∨
      (∀ c, c ^ 4 = b ^ 4 → ‖b‖ / 8 ≤ ‖detAt x - c‖) ∧ ∀ g, Lives A b (F.z * g.1) → ∀ G : List (Term F (m + 1)), F.cls (F.near F.z U) (poly g G) = 0 := by
    have ball {c r} (lt : ‖detAt x - c‖ < r) := inter_mem ((A k).isOpen.mem_nhds mem) ((Polar.continuous_det.sub continuous_const).norm.continuousAt.eventually_lt_const lt)
    by_cases! near : ∃ c, c ^ 4 = b ^ 4 ∧ ‖detAt x - c‖ < ‖b‖ / 8
    · obtain ⟨c, root, lt⟩ := near
      refine .inl ((on.and (conv _ (ball lt))).mono fun p ⟨on, y, ⟨mem, lt⟩, has⟩ => on.trans_eq (Set.indicator_of_mem (fun j v i label => ?_) _).symm)
      obtain rfl := h.apart label has i mem
      exact ⟨c, mem_roots.2 root, h.unique has label ▸ le_of_lt lt⟩
    refine .inr ⟨near, fun g lives G => (poly_congr (h := 0) (((conv.exists_chart mem F.z).choose_spec 0 _ (ball (c := detAt x) (r := ‖b‖ / 16) (by simpa))).mono ?_) G).trans
      (by simp [cls_poly])⟩
    rintro p ⟨y, ⟨mem, lt : ‖detAt y - _‖ < _⟩, has, -⟩
    refine .trans (by_contra fun ne => ?_) (mul_zero _).symm
    obtain ⟨c, root, le⟩ := lives k p y mem has ne
    linarith [near c root, norm_sub_le_norm_sub_add_norm_sub (detAt x) (detAt y) c, norm_sub_rev (detAt x) (detAt y)]
  refine ⟨B, _, fun i => G₀ i ++ univ.toList.flatMap (G i), shifted, ⟨fun {g R} base lives => ?_, fun L ε pε => ?_⟩, fun L ε pε => ?_⟩
  · obtain ⟨B, pB, slim, top⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun k => (single k).hasScaleNormBound_poly (h.slender k) (h.fit k) h.one (h.narrow k) (shape k).choose_spec base).and
      (eventually_all.2 fun k => eventually_ge_atTop (single k).bounded.choose))).exists
    have pR := base.pos; have := large_scale_norm_const_pos (F := F) (Z := Z)
    refine ⟨R * B₀ + R * largeScaleNormConstant F Z * B₀ + (B * (1 / 2) + B * B), by positivity, fun L => .of_mul (fun _ => poly_mem _ _) (R * B₀ + B) fun ε pε => ?_⟩
    filter_upwards [late L pε, choice.close ε pε] with i ⟨big, small⟩ close U ⟨fin, ⟨l, lt, level⟩, on⟩
    obtain ⟨green, follows⟩ := green i l (lt.trans_le big) U level (on.mono fun _ on => (deep on).2.1)
    have null {G : List (Term F (m + 1))} (z : F.cls (F.near F.z U) (poly g G) = 0) := slim_of_norm_cls_le (Z := Z) (poly_mem _ _) (norm_le_zero_iff.2 z)
    by_cases! conv : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
    swap; · exact (null (by rw [total, map_add, follows.1 (⟨fin.1, conv ·⟩), (sum i level on g).1 (⟨fin.1, conv ·⟩), add_zero])).mono (by positivity) (by positivity)
    obtain ⟨k, x, mem, conv⟩ := conv
    obtain inside | ⟨-, zero⟩ := split mem conv on
    swap; · exact (null (zero g lives _)).mono (by positivity) (by positivity)
    have pV := on.mono fun _ on => (deep on).2.2
    obtain ⟨t, beside, -⟩ := ((h.slender k).exists_low (h.fit k) h.one).exists.choose_spec conv mem level pV
    have first : HasScaleNormBound F Z U (poly g (G₀ i) - X (F.z * g.1) * frozen U (G₀ i)) (R * B₀) (ε * (R * B₀)) := fun N => by grw [green.rest N base, small]; apply le_of_eq; ring
    rw [total, ← sub_add_cancel (poly g (G₀ i)) (X (F.z * g.1) * frozen U (G₀ i))]
    exact ((first.add (hasScaleNormBound_mul g.2.one pR base.first frozen_mem green.bound)).add ((slim k (close k) conv mem level pV inside ((single k).bounded.choose_spec
      (conv.mem_points mem inside) beside)).congr (poly_mem _ _) (sum_mem fun _ _ => poly_mem _ _) ((sum i level on g).2 k x mem conv))).mono
        (by gcongr; exacts [by simp, top k]) (by linarith)
  · filter_upwards [late L (half_pos pε), choice.close _ (half_pos pε)] with i ⟨big, small⟩ close U ⟨fin, ⟨l, lt, level⟩, on⟩
    obtain ⟨-, follows⟩ := green i l (lt.trans_le big) U level (on.mono fun _ on => (deep on).2.1)
    refine ⟨fun esc g => by rw [total, map_add, follows.1 esc, (sum i level on g).1 esc, add_zero], fun k x mem conv => ?_⟩
    by_cases inside : ∀ᶠ p in U, 0 < sector A b V₀ p
    swap
    · obtain ⟨far, zero⟩ := (split mem conv on).resolve_left inside
      refine ⟨0, 0, hasForm_frozen (G := []) conv mem fin.1 (.zero nofun), fun c root lt => (lt.not_ge (far c root)).elim, fun s lives => ?_⟩
      have := s.pos; have := linearApproxConst_pos (F := F) (m := m)
      rw [zero _ (lives.resolve_right inside), map_zero, mul_zero, sub_zero, norm_zero]; positivity
    obtain ⟨_, v, p₁, l₁, e₁⟩ := follows.2 k x mem conv
    obtain ⟨w, p₂, l₂⟩ := close k x (conv.mem_points mem inside)
    have form := (hasForm_frozen conv mem fin.1 p₁).add (hasForm_frozen conv mem fin.1 p₂)
    have error := (Atlas.jetLE_zero.sub (l₁.add l₂)).congr (b := jet v x + jet w x - (ω k x + θ k x)) (d := ε) (by abel) (by linarith)
    refine ⟨_, _, form, fun c root lt => eq k x c (mem_roots.2 root) lt.le ▸ error.1, fun {g R} sized _ => ?_⟩
    obtain ⟨Λ, norm, prod, eq⟩ := sized.exists_linear conv mem fin.1 m
    replace prod := prod (f := 1) (h := 1) form (.of_forall fun _ _ _ => rfl)
    rw [one_times, mul_one] at prod
    rw [← prod, total, map_add, e₁, (sum i level on g).2 k x mem conv, eq p₁, eq p₂, ← Λ.map_add, ← Λ.map_sub]
    refine le_of_eq_of_le (congrArg (‖Λ ·‖) (Prod.ext (sub_self _) ?_)) (norm (0, _) _ ⟨.of_le .zero pε.le, error.2, error.3, error.4⟩)
    simp only [Prod.snd_sub, Prod.snd_add, (single k).closed x (conv.mem_points mem inside), add_neg_cancel]
  filter_upwards [late L pε, computes L ε pε] with i ⟨big, small⟩ computes U ⟨fin, ⟨l, lt, level⟩, on⟩ same
  obtain ⟨-, follows⟩ := green i l (lt.trans_le big) U level (on.mono fun _ on => (deep on).2.1)
  replace computes := computes U fin ((on.mono fun _ on => (deep on).1).and (level.mono fun p h => h.2.trans (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))))
  rw [total, add_sub_add_right_eq_sub, map_sub]
  by_cases! conv : ∃ k, ∃ x ∈ (A k).Ω, (A k).Converges U x
  swap; · have := base.pos; have := linearApproxConst_pos (F := F) (m := m); rw [computes.1 (⟨fin.1, conv ·⟩), follows.1 (⟨fin.1, conv ·⟩), sub_self, norm_zero]; positivity
  obtain ⟨k, x, mem, conv⟩ := conv
  obtain ⟨⟨_, _, p₁, l₁, e₁⟩, _, _, p₂, l₂, e₂⟩ := And.intro (computes.2 k x mem conv) (follows.2 k x mem conv)
  obtain ⟨Λ, norm, -, eq⟩ := base.toSized.exists_linear conv mem fin.1 m
  rw [e₁ g same, e₂, eq p₁, eq p₂, ← Λ.map_sub]
  exact norm _ _ ((l₁.sub l₂).congr (sub_sub_sub_cancel_left ..).symm (by linarith))

end Single

end FormsAsCovers.Infinity.True
