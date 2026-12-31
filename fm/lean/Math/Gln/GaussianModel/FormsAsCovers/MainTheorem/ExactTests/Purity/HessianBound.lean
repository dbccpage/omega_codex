import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.ConvexDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.DivisorBound

noncomputable section
namespace FormsAsCovers.Summit.Exact.Theta
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.True.Base
open FormsAsCovers.Infinity.Norm (Fibre Setup Fn)
open FormsAsCovers.Near.Arch (reDet imDet Around)
open FormsAsCovers.Near.Copy (whole isWhole)
open Grand.Limit (Divisors IsConvex units)
variable {n : ℕ} {P : Type} [Divisors P]

open FormsAsCovers.Infinity.Unit (jet_add jet_const_mul) in
open Polar in
theorem eventually_root [NeZero n] (L : Labels n P) : ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Fibre Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = L.z → F.H = H →
    ∀ {A : Norm.Atlas n F} {N κ}, L.IsAtlas A N κ y₀ → ∀ x ∈ A.Ω, ∀ t > (0 : ℝ), ‖yAt x‖ = t ^ 8 → ∀ β ∈ ({reDet, imDet} : Set (Fn n)), ∀ ε > 0,
      F.Over A.At x ε fun p y => F.z p * (64 * Real.exp (14 * (‖detAt x‖.log / 8)) * t ^ 14 * (root y - root x) ^ 2 - (β.1 y - β.1 x) ^ 2) := by
  obtain ⟨y₁, p₁, lifts⟩ := L.eventually_lifts
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  filter_upwards [Ioc_mem_nhdsGT p₁, Ioc_mem_nhdsGT p₂] with y₀ l₁ l₂
  filter_upwards [lifts, flat] with H lifts flat Y F hY ez eH A N κ atlas x mem t pt ey β part ε pε
  obtain ⟨hp, hα, ne, small⟩ : x ∈ domain n y₀ := atlas.domain ▸ mem
  have y : yAt x ≠ 0 := norm_pos_iff.1 (ey ▸ pow_pos pt 8)
  rw [atlas.labels]
  refine Labels.Loc.cover hY (lifts F hY ez eH x hp ne (small.le.trans l₁.2)) hp hα ne (fun _ c d e y => by simp only [phase_invariant_root c d e y, β.2.2 c d e y]) ?_
  obtain ⟨d, nd, ed⟩ := fderiv_part ne part
  obtain ⟨r, er⟩ : ∃ r, r = 64 * Real.exp (14 * (‖detAt x‖.log / 8)) * t ^ 14 := ⟨_, rfl⟩
  have s := contDiffAt_root ne y
  have sβ : ContDiffAt ℝ 2 β.1 x := β.2.1.contDiffAt.of_le (by norm_cast)
  have s₁ := (s.sub (contDiffAt_const (c := root x))).pow 2; have s₂ := (sβ.sub (contDiffAt_const (c := β.1 x))).pow 2
  refine (flat x hp hα ne (small.le.trans l₂.2) 0 (fun y => r * (root y - root x) ^ 2 + -1 * (β.1 y - β.1 x) ^ 2)
    (weight_zero fun c d e y => by simp only [phase_invariant_root c d e y, β.2.2 c d e y]) ((contDiffAt_const.mul s₁).add (contDiffAt_const.mul s₂)) ?_ ε pε).congr
    fun _ _ => by rw [ez, eH, er]; ring
  rw [jet_add (contDiffAt_const.mul s₁) (contDiffAt_const.mul s₂), jet_const_mul s₁, jet_const_mul s₂, jet_square s, jet_square sβ]
  refine flat_squares (c := (root x / 8 : ℝ) / yAt x) ?_ (by rw [div_mul_cancel₀ _ y]; rfl) fun a b => ⟨fderiv_root ne y a b, ed a b⟩
  have det : ‖d‖ = Real.exp (‖detAt x‖.log / 8) ^ 8 := by rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by simp), Real.exp_log (by positivity), nd]
  have : root x = Real.exp (‖detAt x‖.log / 8) * t := by
    rw [root, norm_mul, ey, Real.log_mul (by positivity) (by positivity), add_div, Real.exp_add, Real.log_pow]; simp [Real.exp_log pt]
  rw [norm_div, this, Complex.norm_of_nonneg (by positivity), ey, det, er, show Real.exp (14 * _) = _ from Real.exp_nat_mul _ 14]
  field_simp; norm_num

open Real (exp log exp_pos)

theorem abs_exp_sub {a b M : ℝ} (x : exp a ≤ M) (y : exp b ≤ M) : |exp b - exp a| ≤ M * |b - a| :=
  (Real.exp_monotone.convex_le M).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt) (fun r m => (Real.abs_exp r).trans_le m) x y

theorem IsSteep.root_le {Q : Type} {At : Q → _} {w C p q r s a b t} (h : IsSteep At w C) (one : 1 ≤ C) (pt : 0 < t) (deep : C + 1 ≤ -8 * log t) (x : At p r a) (y : At q s b) (hr : |r| ≤ 2) (hs : |s| ≤ 2)
    (ha : |a - -8 * log t| ≤ 4⁻¹) (hb : |b - -8 * log t| ≤ 4⁻¹) :
    (exp ((s - b) / 8) - exp ((r - a) / 8)) ^ 2 ≤ 2592 * C ^ 2 * (t ^ 2 * (w q - w p) ^ 2 + (exp s - exp r) ^ 2 / t ^ 6) := by
  rw [abs_le] at ha hb
  have close := h.close x y hr hs (by linarith) (by linarith) (abs_le.2 (by constructor <;> linarith))
  have low {r} (h : |r| ≤ 2) := exp_le_nine ((neg_le_abs r).trans h)
  have three {x} (k : ℤ) (le : x ≤ 1 + k * log t) : exp x ≤ 3 * t ^ k := by grw [le, Real.exp_add, Real.exp_one_lt_three, ← Real.log_zpow, Real.exp_log (by positivity)]
  have side {r s} (h : |r| ≤ 2) : s - r ≤ 9 * |exp s - exp r| := by
    grw [← low h, ← le_abs_self, mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.add_one_le_exp]; linarith
  have det := abs_sub_le_iff.2 ⟨side (s := s) hr, abs_sub_comm (exp r) _ ▸ side hs⟩
  have small : t ≤ 1 := (Real.log_nonpos_iff pt.le).1 (by linarith)
  have key : |exp ((s - b) / 8) - exp ((r - a) / 8)| ≤ 36 * C * (t * |w q - w p| + |exp s - exp r| / t ^ 3) := by
    grw [abs_exp_sub (three 1 (by push_cast; linarith [le_of_abs_le hr])) (three 1 (by push_cast; linarith [le_of_abs_le hs])), ← sub_div, sub_sub_sub_comm, abs_div, abs_sub, close,
      three (x := max a b / 2) (-4) (by push_cast; obtain e | e := max_choice a b <;> linarith)]
    nth_grw 1 [det.trans (show _ ≤ 9 * |exp s - exp r| * (C / t ^ 4) by grw [small, ← one]; simp)]
    grw [det, Nat.abs_ofNat, zpow_neg, zpow_ofNat, zpow_ofNat, ← sub_nonneg]; field_simp; ring_nf; positivity
  grw [← sq_abs, key, mul_pow, add_sq_le]; simp only [mul_pow, div_pow, sq_abs]; apply le_of_eq; ring

section
variable {F : Setup (whole P)} {w Z u : P → ℝ} (bowl : IsCurvedDivisor F.z w Z) (above : IsConvex (F.H - Z))
include bowl above

theorem IsCurvedDivisor.exists_coord (l : ℕ) : ∃ g : F.coords, g.1 = dial F.z w l ∧ True.OnBase ⟨Z, bowl.1.convex⟩ g ((l + 2) ^ 4) := by
  have one : (1 : ℝ) ≤ l + 2 := by linarith [l.cast_nonneg (α := ℝ)]
  have dom {R u} (p : 0 ≤ R) (h : (whole P).Dominates (R • Z) u) : F.Dom R u := h.mono (smul_sub R F.H Z ▸ (whole P).Convex.smul_mem p above)
  have le p : |dial F.z w l p| ≤ (l + 2) ^ 4 := (abs_of_nonneg (dial_mem l p).1).trans_le ((dial_mem l p).2.trans (le_self_pow₀ one four_ne_zero))
  have two := (bowl.3 l).mono (H' := ((l + 2 : ℝ) ^ 4) ^ 2 • Z) (by rw [← sub_smul]; exact (whole P).Convex.smul_mem (sub_nonneg.2 (le_self_pow₀ (one_le_pow₀ one) two_ne_zero)) bowl.1.convex)
  have pos : (0 : ℝ) < (l + 2) ^ 4 := by positivity
  exact ⟨⟨_, ⟨_, pos.le, le⟩, ⟨_, pos.le, dom pos.le (bowl.2 l)⟩, _, pos.le, dom pos.le (bowl.3 l)⟩, rfl, ⟨pos, le, dom pos.le (bowl.2 l), dom (sq_nonneg _) two⟩, bowl.1, bowl.2 l, two⟩

set_option maxHeartbeats 400000 in
theorem IsCurvedDivisor.narrow {A : Norm.Atlas n F.toFibre} {x C t r} (steep : IsSteep (fun p r a => ∃ x, A.At p x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a)) (w / F.z) C) (one : 1 ≤ C)
    (pos : ∀ {p y}, A.At p y → 0 < F.z p) (mem : x ∈ A.Ω) (near : |log ‖detAt x‖| ≤ 1) (pt : 0 < t) (ey : ‖yAt x‖ = t ^ 8) (tame : u ∈ F.Tame) (eu : Around A x fun p y => u p = F.z p * root y)
    (flat : ∀ β ∈ ({reDet, imDet} : Set (Fn n)), ∀ ε > 0, F.Over A.At x ε fun p y => F.z p * (r * (root y - root x) ^ 2 - (β.1 y - β.1 x) ^ 2)) (pr : 0 ≤ r) (le : r ≤ 576 * t ^ 14)
    (deep : C + 1 ≤ -8 * log t) (small : 9216 * (2592 * C ^ 2) * (C * (1 - 8 * log t) + 2) ^ 5 * t ^ 2 ≤ 1) {β : Fn n} (part : β ∈ ({reDet, imDet} : Set (Fn n))) {ε} (pε : 0 < ε) :
    F.Over A.At x ε fun p y => t ^ 14 * Z p - F.z p * (β.1 y - β.1 x) ^ 2 := over_of_points fun U conv => by
  have py : 0 < ‖yAt x‖ := ey ▸ pow_pos pt 8; have ne := (A.ne mem).2.2; have cy := True.continuousAt_y mem; have cd := (Polar.continuous_det.continuousAt (x := x)).norm
  have top : 0 ≤ C * (1 - 8 * log t) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨l, lo, hi⟩ : ∃ l : ℕ, l ≤ C * (1 - 8 * log t) ∧ C * (1 - 8 * log t) ≤ l + 2 := ⟨_, Nat.floor_le top, by linarith [Nat.lt_floor_add_one (C * (1 - 8 * log t))]⟩
  obtain ⟨⟨g, eg, base⟩, _, chart⟩ := And.intro (bowl.exists_coord above l) (conv.exists_chart mem F.z)
  have coord (β : Fn n) : ∃ b : F.coords, Tendsto b.1 (F.near F.z U) (𝓝 0) ∧ Around A x fun p y => b.1 p = β.1 y - β.1 x :=
    let ⟨b, e⟩ := Near.Arch.exists_coord mem β; ⟨_, True.tendsto_centre (True.tendsto_of_around conv mem β e), e.mono fun y e p a => by simp [e p a]⟩
  choose b lim eb using coord
  have second {β} (i : β ∈ ({reDet, imDet} : Set (Fn n))) : F.Semi (F.near F.z U) fun p => F.z p * (r * (u p / F.z p - root x) ^ 2 - (b β).1 p ^ 2) := fun ε p =>
    True.above_of_over conv mem (flat β i ε p) ((Eventually.and eu (eb β)).mono fun y e p a => by dsimp only; rw [e.1 p a, e.2 p a, mul_div_cancel_left₀ _ (pos a).ne'])
  have close := chart 0 _ (Eventually.and ((cd.eventually_const_lt (norm_pos_iff.2 ne)).and (cy.eventually_const_lt py)) <|
    (((cd.log (by positivity)).abs.eventually_le_const (near.trans_lt one_lt_two)).and ((cy.log py.ne').fun_neg.eventually (p := fun a => |a - -8 * log t| ≤ 4⁻¹)
      (by simpa [ey] using! Metric.closedBall_mem_nhds (-8 * log t) (show 0 < 4⁻¹ by simp) |> (mem_of_superset · fun a m => (Real.dist_eq ..).ge.trans m)))).and
      (Eventually.and eu (Eventually.and (eb reDet) (eb imDet))))
  replace close := close.mono (q := fun p => ∃ (d : ℂ) (a : ℝ), (∃ x, A.At p x ∧ ‖detAt x‖ = exp (log ‖d‖) ∧ ‖yAt x‖ = exp (-a)) ∧ 0 < ‖d‖ ∧ (|log ‖d‖| ≤ 2 ∧ |a - -8 * log t| ≤ 4⁻¹) ∧
      g.1 p = (w / F.z) p ∧ u p / F.z p = exp ((log ‖d‖ - a) / 8) ∧ (b reDet).1 p = d.re - reDet.1 x ∧ (b imDet).1 p = d.im - imDet.1 x) fun p ⟨y, ⟨⟨pd, py⟩, near, e₁, e₂, e₃⟩, a, _⟩ => by
    have has : ∃ x, A.At p x ∧ ‖detAt x‖ = exp (log ‖detAt y‖) ∧ ‖yAt x‖ = exp (- -log ‖yAt y‖) := ⟨y, a, (Real.exp_log pd).symm, by rw [neg_neg, Real.exp_log py]⟩
    have depth : _ ≤ -log ‖yAt y‖ - _ ∧ -log ‖yAt y‖ - _ ≤ _ := abs_le.1 near.2
    have size := steep.size has near.1 (by linarith)
    exact ⟨_, _, has, pd, near, (congrFun eg p).trans ((congrArg (max · 0) (min_eq_left (size.2.trans (hi.trans' (by gcongr; linarith))))).trans (max_eq_left size.1)),
      by rw [e₁ p a, mul_div_cancel_left₀ _ (pos a).ne', root, norm_mul, Real.log_mul pd.ne' py.ne', sub_neg_eq_add], e₂ p a, e₃ p a⟩
  obtain ⟨K, pK, eK⟩ : ∃ K > 0, 2592 * C ^ 2 = K := ⟨_, by positivity, rfl⟩
  have first := semi_squares (F := F) (u := ![F.z * (g - Near.Arch.value U g • 1).1, F.z * (b reDet).1, F.z * (b imDet).1, u - root x • (F.z * (1 : F.coords).1)])
    (f := ![(g - Near.Arch.value U g • 1).1, (b reDet).1, (b imDet).1, fun p => u p / F.z p - root x]) ![K * t ^ 2, K / t ^ 6, K / t ^ 6, -1]
    (by intro i; fin_cases i; exacts [(g - _).2.one, (b _).2.one, (b _).2.one, sub_mem tame (F.Tame.smul_mem _ (1 : F.coords).2.one)])
    (by
      intro i; fin_cases i
      exacts [True.tendsto_centre (Near.Arch.tendsto_value U g), lim _, lim _, tendsto_sub_nhds_zero_iff.2 fun S o => Around.near (A := A) (Q := fun p => u p / F.z p ∈ S)
        ((Eventually.and eu ((contDiffAt_root ne (norm_pos_iff.1 py)).continuousAt o)).mono fun y e p a => by dsimp only; rw [e.1 p a, mul_div_cancel_left₀ _ (pos a).ne']; exact e.2) conv mem]) close
    (fun p ⟨_, _, ⟨_, a, _⟩, _⟩ i => by
      fin_cases i; exacts [rfl, rfl, rfl, show u p - root x * (F.z p * 1) = F.z p * (u p / F.z p - root x) by have := pos a; field_simp])
    fun p ⟨d, a, x, pd, i, e⟩ q ⟨d', a', y, pd', j, e'⟩ => by
      have le := steep.root_le one pt deep y x j.1 i.1 j.2 i.2
      grw [eK, Real.exp_log pd, Real.exp_log pd', ← sq_abs (‖d‖ - _), abs_norm_sub_norm_le, Complex.sq_norm, Complex.normSq_apply] at le
      simp only [Fin.sum_univ_four]; dsimp; simp only [e, e']; dsimp at le ⊢; linear_combination le
  have less : t ≤ 1 := (Real.log_nonpos_iff pt.le).1 (by linarith); have big : (1 : ℝ) ≤ l + 2 := by linarith [l.cast_nonneg (α := ℝ)]
  grw [eK, ← lo] at small
  have weak : 4 * r * (K / t ^ 6) ≤ 1 := by
    grw [← small, ← one_le_pow₀ big, le, ← pow_le_pow_of_le_one pt.le less (show 2 ≤ 8 by simp), ← sub_nonneg]; field_simp; ring_nf; positivity
  have value : |Near.Arch.value U g| ≤ l + 2 := le_of_tendsto' ((Near.Arch.tendsto_value U g).mono_left (Near.Arch.le_near ((conv _ univ_mem).mono fun _ ⟨_, _, a⟩ => pos a))).abs
    fun p => eg ▸ (abs_of_nonneg (dial_mem l p).1).trans_le (dial_mem l p).2
  have square : IsConvex ((4 * (l + 2 : ℝ) ^ 5) • Z - F.z * (g - Near.Arch.value U g • 1).1 ^ 2) :=
    (IsConvex.add (IsConvex.add ((bowl.3 l).smul (c := 1) (a := l + 2) (by simpa)).2 ((bowl.2 l).smul (c := 2 * Near.Arch.value U g) (a := 2 * (l + 2)) (by simpa)).1)
      (bowl.1.smul (c := Near.Arch.value U g ^ 2) (a := (l + 2) ^ 5) (by grw [abs_pow, value]; exact pow_le_pow_right₀ big (by simp))).2).congr fun p => by simp [eg]; ring
  have sq β (c : ℝ) (le : 1 ≤ c) := (Setup.semi_sq (lim β)).smul (sub_nonneg.2 (weak.trans le))
  have all c d (x : 1 ≤ c) (y : 1 ≤ d) := True.semi_add (True.semi_add (first.smul (show 0 ≤ 4 * r by positivity)) ((True.semi_add (second (.inl rfl)) (second (.inr rfl))).smul zero_le_two))
    (True.semi_add (True.semi_add (sq reDet c x) (sq imDet d y)) (True.semi_of_convex (F := F) ((square.const_mul (show 0 ≤ 4 * r * (K * t ^ 2) by positivity)).add
      (IsConvex.const_mul bowl.1.convex (show 0 ≤ t ^ 14 - 4 * r * (K * t ^ 2) * (4 * (l + 2) ^ 5) by grw [le]; linear_combination t ^ 14 * small)))))
  obtain ⟨S, ⟨E, d, le, sub⟩, v, cv, eq⟩ := (show F.Semi (F.near F.z U) fun p => t ^ 14 * Z p - F.z p * (b β).1 p ^ 2 by
    obtain rfl | rfl := part
    exacts [(all 1 2 le_rfl one_le_two).congr (.of_forall fun _ => by simp [Fin.sum_univ_four]; ring),
      (all 2 1 one_le_two le_rfl).congr (.of_forall fun _ => by simp [Fin.sum_univ_four]; ring)]) ε pε
  exact ⟨E, le, d, v, cv, (eb β).mono fun y e p a q => by rw [← e p a, ← eq (sub p (pos a) (pos a) q)]; rfl⟩

end

theorem IsCurvedDivisor.eventually_narrow [NeZero n] {L : Polar.Labels n P} {w Z G C} (bowl : IsCurvedDivisor L.z w Z) (one : 1 ≤ C) (bounds : ∀ᶠ y₀ in 𝓝[>] 0, BoundsRoot L y₀ G)
    (steep : IsSteep (fun p r a => ∃ κ x, L.At κ p x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a)) (w / L.z) C) :
    ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ H in Polar.large P, ∀ F : Setup (whole P), F.z = L.z → F.H = H → ∀ {A : Norm.Atlas n F.toFibre} {N κ}, L.IsAtlas A N κ y₀ → True.IsNarrow A Z := by
  obtain ⟨t₀, p₀, small⟩ := (nhdsGT_basis 0).eventually_iff.1 <| (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually <| (eventually_ge_atTop C).and
    (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).const_mul (9216 * (2592 * C ^ 2) * (11 * C) ^ 5)).eventually_le_const (u := 1) (by simp))
  filter_upwards [bounds, eventually_root L, Ioc_mem_nhdsGT (pow_pos p₀ 8)] with y₀ bounds flat ⟨_, low⟩
  obtain ⟨⟨u, cu, eu⟩, v, cv, ev⟩ := And.intro (bounds 1 (by simp)) (bounds (-1) (by simp))
  filter_upwards [flat, Polar.eventually_above bowl.1.convex, True.Wall.eventually_tame isWhole (s := {u - v})
    (Set.singleton_subset_iff.2 (sub_mem (Tests.Space.mem_div (Y := whole P) cu) (Tests.Space.mem_div (Y := whole P) cv))) (by simp)]
    with H flat above tame F ez eH A N κ atlas x mem near t pt ey β part ε pε
  have label {p x} (on : A.At p x) : ∃ κ y, L.At κ p y ∧ detAt x = detAt y ∧ ‖yAt x‖ = ‖yAt y‖ := by
    rw [atlas.labels] at on
    obtain ⟨y, ⟨κ, on, -⟩, b, d, e, rfl⟩ := on
    exact ⟨κ, y, on, Norm.Same.base (Γ := ⊤) ⟨1, trivial, b, d, e, by simp [Norm.translate]⟩⟩
  have same {p r a} : (∃ x, A.At p x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a)) → ∃ κ x, L.At κ p x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a) :=
    fun ⟨_, on, e⟩ => (label on).imp fun _ => .imp fun _ => .imp_right fun k => by rwa [← k.1, ← k.2]
  have inside {x} (i : x ∈ A.Ω) : x ∈ Polar.domain n y₀ := atlas.domain ▸ i
  obtain ⟨deep, small⟩ := small (x := t) ⟨pt, lt_of_pow_lt_pow_left₀ 8 (le_of_lt p₀) (ey ▸ (inside mem).2.2.2.trans_le low)⟩
  simp only [Function.comp, neg_neg, Real.exp_log pt] at deep small
  refine IsCurvedDivisor.narrow (w := w) (ez ▸ bowl) (eH ▸ above) (ez ▸ ⟨(steep.1 <| same ·), fun a b => steep.2 (same a) (same b)⟩) one (fun a => let ⟨_, _, a, _⟩ := label a; ez ▸ (L.tame a).1) mem near pt ey
    (F.Tame.smul_mem (4⁻¹ : ℝ) (tame F eH rfl)) ?_ (flat F.toFibre isWhole ez eH atlas x mem t pt ey) (by positivity)
    (by grw [exp_le_nine (by linarith [le_of_abs_le near])]; linarith) (by linarith) (small.trans' ?_) part pε
  · filter_upwards [A.isOpen.mem_nhds mem, (Polar.continuous_det.continuousAt.norm.log (norm_ne_zero_iff.2 (A.ne mem).2.2)).abs.eventually_le_const (near.trans_lt one_lt_two)] with y i near p a
    obtain ⟨⟨κ, y', on, e, e'⟩, -, -, ne, lt⟩ := And.intro (label a) (inside i)
    rw [e] at ne near; rw [e'] at lt
    simp only [Pi.smul_apply, Pi.sub_apply, eu κ p y' on ne near lt.le, ev κ p y' on ne near lt.le, ez, show root y = root y' by simp only [root, norm_mul, e, e'], smul_eq_mul]; ring
  have : 0 ≤ 1 - 8 * log t := by linarith
  grw [pow_le_of_le_one pt.le ((Real.log_nonpos_iff pt.le).1 (by linarith)) two_ne_zero, show C * (1 - 8 * log t) + 2 ≤ 11 * C * -log t by nlinarith]; linarith

def HasCurvedDivisor (Own : (P → ℝ) → Prop) (z w : P → ℝ) : Prop := ∃ Z, Own Z ∧ IsCurvedDivisor z w Z ∧ ∃ C ≥ 0, ∀ p, Z p ∈ Set.Icc 0 (C * (z p + max (-w p) 0))

theorem hasBowl {Q : Type} [Divisors Q] {S : Set P} {φ : P → Q} (pulls : True.Pulls S φ) {Own : (P → ℝ) → Prop} (own : ∀ u, IsConvex u → Own (True.pull S φ u)) {z w : Q → ℝ} {z' w'}
    (cz : IsConvex z) (pz : 0 ≤ z) (ez : True.pull S φ z = z') (unit : w ∈ units Q) (ew : True.pull S φ w = w') : HasCurvedDivisor Own z' w' := by
  subst ez ew
  obtain ⟨Z, bowl, C, pC, size⟩ := exists_isCurvedDivisor_mem_Icc cz pz unit
  have move {c : ℝ} {u v} (d : (whole Q).Dominates (c • Z) u) (e : ∀ p, True.pull S φ u p = v p) : (whole P).Dominates (c • True.pull S φ Z) v :=
    funext e ▸ pulls.dominates Near.Copy.isWhole (c := c) (Z := Z) (u := u) ⟨d.1, d.2⟩
  refine ⟨_, own Z bowl.1.convex, ⟨one_smul ℝ (True.pull S φ Z) ▸ move (by simpa using bowl.1) fun _ => rfl, fun l => move (bowl.2 l) fun p => ?_, fun l => move (bowl.3 l) fun p => ?_⟩, C, pC,
    fun p => by by_cases i : p ∈ S <;> [simpa [True.pull, i] using size (φ p); simp [True.pull, i]]⟩ <;> by_cases i : p ∈ S <;> simp [True.pull, dial, i]

open Grand NumberField in
theorem exists_plain [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {pr : P → Graph.Pair n}
    {k ε υ G Own} [NeZero k] (pε : 0 < ε) (good : ∀ p, pr p ∈ Pole.good n ε) {K : Patch.Complexify n k} {L : Polar.Labels k P}
    (line : HasCurvedDivisor Own L.z υ) (dets : ∀ f, HasCurvedDivisor Own L.z fun p => (pr p).det.G f) (add : ∀ {u v}, Own u → Own v → Own (u + v))
    (ez : ∀ p, L.z p = (pr p).chain.z) (label : ∀ p x, detAt x ≠ 0 → ((∃ κ, L.At κ p x) ↔ ∃ κ, Polar.HasLabel K (Tube.view (pr p).chain 1) κ x)) (bounds : ∀ᶠ y₀ in 𝓝[>] 0, BoundsRoot L y₀ G) :
    ∃ Z ≥ 0, (Own Z ∧ IsTied pr υ Z) ∧ IsCurvedDivisor L.z υ Z ∧ (∃ C, ∀ p, ((pr p).chain.z = 0 ↔ (pr p).chain.mirror.z = 0) → (Pole.IsQuaternion (pr p).det → (pr p).det.mirror.z ≤ 3 / 2 * (pr p).det.z) →
      Z p ≤ C * ((pr p).chain.z + max (-υ p) 0)) ∧
      ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ H in Polar.large P, ∀ F : Norm.Setup (whole P), F.z = L.z → F.H = H → ∀ {A : Norm.Atlas k F.toFibre} {N κ}, L.IsAtlas A N κ y₀ → True.IsNarrow A Z := by
  obtain ⟨⟨X, oX, line, A, pA, x⟩, Y, oY, bowl, B, pB, y⟩ := And.intro line (show HasCurvedDivisor Own L.z (theta ∘ pr) from dets _)
  obtain ⟨⟨D, pD, pole⟩, C, steep, one⟩ := And.intro (exists_pole_le hi two) ((eventually_isSteep hi two K pε).and (eventually_ge_atTop 1)).exists
  have same {p r a} : (∃ κ x, L.At κ p x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a)) →
      pr p ∈ Pole.good n ε ∧ ∃ κ x, Polar.HasLabel K (Tube.view (pr p).chain 1) κ x ∧ ‖detAt x‖ = exp r ∧ ‖yAt x‖ = exp (-a) :=
    fun ⟨κ, x, on, e⟩ => ⟨good p, ((label p x (norm_pos_iff.1 (e.1 ▸ exp_pos r))).1 ⟨κ, on⟩).imp fun _ h => ⟨x, h, e⟩⟩
  have tied : IsTied pr υ (X + Y) := .of (A + B) fun p => by
    have a := (x p).2; have b : Y p ≤ B * (L.z p + max (-theta (pr p)) 0) := (y p).2
    rw [ez] at a b; rw [Pi.add_apply]; linarith [mul_nonneg pA (le_max_right (-theta (pr p)) 0), mul_nonneg pB (le_max_right (-υ p) 0)]
  refine ⟨X + Y, fun p => add_nonneg (x p).1 (y p).1, ⟨add oX oY, tied⟩, line.mono (by simpa using! bowl.1.convex), ⟨A + B * (1 + D), fun p a b => ?_⟩,
    (bowl.mono (by simpa using! line.1.convex)).eventually_narrow one bounds (funext ez ▸ ⟨(steep.1 <| same ·), fun a b => steep.2 (same a) (same b)⟩)⟩
  grw [Pi.add_apply, (x p).2, (y p).2, ez, show max (-(theta ∘ pr) p) 0 ≤ _ from max_le (pole _ a b) (mul_nonneg pD (pr p).chain.z_nonneg), ← sub_nonneg]
  ring_nf; positivity

end FormsAsCovers.Summit.Exact.Theta
