import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.DeepBandEdges
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Homogeneity

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (Layered wider unit_snd)
open FormsAsCovers.Infinity.True.Wall (Data)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X)
variable {P Q : Type} [Divisors P] [Divisors Q] {ζ : Class P} {l : ℕ → ℕ} {m : ℕ} {δ ε a B : ℝ} {κ : TheoryConstantsCost} {D E G u V : P → ℝ}

structure IsPatch (S : Data (whole P)) (π : Patches P) (m i : ℕ) : Prop where
  valid : (patch π i).IsValid m
  weight (p) : |π.w i p| ≤ 1
  cover (p) : π.w i p ≠ 0 → min (π.e i p) (S.W p - π.e i p) ≤ π.G i p
  edge : S.IsEdge (π.G i) (π.Θ i)

section
variable {S : Data (whole P)} {π : Patches P} (pδ : δ ∈ Set.Ioc 0 1) (x : D ∈ (whole P).Div ∧ 0 ≤ D ∧ D ≤ S.W ⊔ 0) (y : E ∈ (whole P).Div ∧ 0 ≤ E ∧ E ≤ S.W ⊔ 0)
  (du : u ∈ (whole P).Div) (low : δ • E ≤ u)
include pδ x y du low

theorem IsPatch.exists_mild {i} (h : IsPatch S π m i) : ∃ θ ∈ mild u S, ∀ (l : ℕ) (G : P → ℝ), (∀ p, 0 < G p → (l + 1) * S.F.z p ≤ S.W p ∧ D p = δ * E p) →
    (whole P).toChow G (π.cycle D i - δ • π.cycle E i) = (whole P).toChow G (θ l) := by
  let v := (patch π i).first (δ • E) - δ • (patch π i).first E
  have dE := h.valid.first y.1 y.2.1
  have dv : v ∈ (whole P).Div := sub_mem (h.valid.first (Submodule.smul_mem _ δ y.1) (smul_nonneg pδ.1.le y.2.1)) (Submodule.smul_mem _ δ dE)
  have size p : |v p| ≤ π.G i p ∧ |v p| ≤ δ * E p := by
    obtain ⟨a, b, c, d⟩ : 0 ≤ E p ∧ E p ≤ max (S.W p) 0 ∧ 0 ≤ π.e i p ∧ 0 ≤ π.G i p := ⟨y.2.1 p, y.2.2 p, h.valid.nonneg p, h.edge.nonneg p⟩
    rw [show v p = π.w i p * (min (δ * E p) (π.e i p) - δ * min (E p) (π.e i p)) by rw [mul_sub, mul_left_comm]; rfl]
    obtain ⟨pos, one⟩ := pδ
    by_cases z : π.w i p = 0
    · simp [z, d]; positivity
    obtain le | lt := le_or_gt (E p) (π.e i p)
    · simp [le, (mul_le_of_le_one_left a one).trans le, d]; positivity
    have top : E p ≤ S.W p := (le_max_iff.1 b).resolve_right (c.trans_lt lt).not_ge
    have := min_le_left (δ * E p) (π.e i p); have := min_le_right (δ * E p) (π.e i p)
    grw [abs_mul, h.weight, one_mul, min_eq_right lt.le, abs_of_nonneg (sub_nonneg.2 (le_min (by gcongr) (mul_le_of_le_one_left c one))), ← h.cover p z]
    exact ⟨le_min (by nlinarith) (by nlinarith), by nlinarith⟩
  have part {w} (d : w ∈ (whole P).Div) (e : ∀ p, |w p| = |v p|) : (fun l => X (beyond S (w ⊔ 0) l) * π.Θ i) ∈ mild u S ∧
      ∀ (l : ℕ) p, (l + 1) * S.F.z p ≤ S.W p → beyond S (w ⊔ 0) l p = max (w p) 0 := by
    have le p : max (w p) 0 ≤ |v p| := e p ▸ max_le (le_abs_self _) (abs_nonneg _)
    refine ⟨mem_mild h.edge (sup_div d (zero_mem _)) du le_sup_right (fun p => (le p).trans (size p).1) fun p => (le p).trans ((size p).2.trans (low p)), fun l p deep => ?_⟩
    refine min_eq_left ((le p).trans ((size p).2.trans ((mul_le_of_le_one_left (y.2.1 p) pδ.2).trans ((y.2.2 p).trans (max_le ?_ ?_))))) <;> dsimp
    · grw [← le_max_left]; nlinarith [l.cast_nonneg (α := ℝ)]
    · positivity
  obtain ⟨a, b⟩ := And.intro (part dv fun _ => rfl) (part (neg_mem dv) fun _ => abs_neg _)
  refine ⟨_, sub_mem a.1 b.1, fun l G on => ?_⟩
  have d₁ := beyond_div (S := S) (sup_div dv (zero_mem _)) l; have d₂ := beyond_div (S := S) (sup_div (neg_mem dv) (zero_mem _)) l
  have dD := h.valid.first x.1 x.2.1
  change (whole P).toChow G (X ((patch π i).first D) * _ - δ • (X ((patch π i).first E) * _)) = _
  simp only [Pi.sub_apply, ← smul_mul_assoc, ← sub_mul, map_mul, map_sub, toChow_smul, mk_X]
  rw [Algebra.smul_def, ← cls_smul δ dE, ← cls_sub dD (Submodule.smul_mem _ δ dE), ← cls_sub d₁ d₂, Space.cls_congr (fun p q => ?_) (sub_mem dD (Submodule.smul_mem _ δ dE)) (sub_mem d₁ d₂)]
  rw [Pi.sub_apply (beyond S _ l), a.2 l p (on p q).1, b.2 l p (on p q).1, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  simp [v, Term.first, (on p q).2]

variable (linear : ζ.IsLinear S.F.z S.W l) (late : ∀ j, j ≤ l j) (h : ∀ i, IsPatch S π m i) (cG : IsConvex (-G)) (on : ∀ p, 0 < G p → G p ≤ S.W p ∧ D p = δ * E p)
include linear late h cG on

theorem exists_slope (I : ℕ) (pε : 0 < ε) : ∃ b ≥ 0, ∀ᶠ T in S.F.theories, ∀ s, IsLong S.F S.τ S.W S.D Empty.elim S.K T s → Layered T S.L S.C → ∀ᶠ j in atTop,
    NormOn T (T.LiesOn (S.deep (l j))) (ζ.poly D j - π.upto D I - δ • (ζ.poly E j - π.upto E I)) (ε * s) → ∀ᶠ θ in 𝓝[>] 0, ∀ χ, T.IsTest (fun _ => True) 1 χ →
      ∀ M, T.LiesOn G M → |T.op (ζ.poly D j - δ • ζ.poly E j) χ M| ≤ T.cost 1 ^ 2 * (ε * s) * T.mass M + b * (s * Near.slope T θ M u) ∧
        (T.LiesOn S.F.z M → |T.op (ζ.poly D j - δ • ζ.poly E j) χ M| ≤ T.cost 1 ^ 2 * (ε * s) * T.mass M + ε * (s * T.mass M)) := by
  choose θ mem eq using fun i => (h i).exists_mild pδ x y du low
  obtain ⟨tiny, b, pb, slope⟩ : ∑ i ∈ range I, π.c i • θ i ∈ mild u S := sum_mem fun i _ => Submodule.smul_mem _ _ (mem i)
  have dz := S.band.dz; have dW := S.band.dW; have dG := div_of_concave cG
  let F (j : ℕ) : Fin 2 → P → ℝ := ![(l j + 2 : ℝ) • S.F.z - S.W, S.W - (l j + 1 : ℝ) • S.F.z]
  have dF j : ∀ i, F j i ∈ (whole P).Div := Fin.forall_fin_two.2 (by constructor <;> dsimp [F] <;> divisor)
  have top j : ζ.poly D j - δ • ζ.poly E j ∈ (whole P).null (F j 0 ⊓ G) := toChow_eq.1 <|
    (linear j δ x y fun p q => ⟨(sub_pos.1 (lt_min_iff.1 q).1).le, (on p (lt_min_iff.1 q).2).2⟩).trans (toChow_smul ..).symm
  have bottom j : π.upto D I - δ • π.upto E I - (∑ i ∈ range I, π.c i • θ i) (l j) ∈ (whole P).null (F j 1 ⊓ G) := toChow_eq.1 <| by
    simp only [Patches.upto, Finset.sum_apply, Pi.smul_apply, map_sum, toChow_smul, ← eq _ (l j) (F j 1 ⊓ G) fun p q => ⟨(sub_pos.1 (lt_min_iff.1 q).1).le, (on p (lt_min_iff.1 q).2).2⟩,
      map_sub, smul_sub, sum_sub_distrib, smul_sum, smul_comm δ]
  refine ⟨b, pb, ?_⟩
  filter_upwards [show ∀ᶠ T in S.F.theories, _ from (tiny ε pε).and slope, S.F.rich (eventually_countable_forall.2 fun j =>
    ((eventually_null (top j) (inf_div (dF j 0) dG)).and (eventually_null (bottom j) (inf_div (dF j 1) dG))).and
      (eventually_local (Y := whole P) cG (F j) (dF j) (c := 2 * l j + 3) (by linarith [(l j).cast_nonneg (α := ℝ)]) fun p q => by
        have : (0 : ℝ) ≤ l j := (l j).cast_nonneg
        have := (on p q).1
        exact (le_total (2 * S.W p) ((2 * l j + 3) * S.F.z p)).elim (fun _ => ⟨0, by dsimp [F]; nlinarith⟩) fun _ => ⟨1, by dsimp [F]; nlinarith⟩))] with T mild all s long layers
  filter_upwards [(tendsto_atTop_mono late tendsto_id).eventually (mild s long layers)] with j ⟨tiny, slope⟩ tail
  filter_upwards [slope] with η slope χ t M lies
  obtain ⟨⟨top, bottom⟩, loc⟩ := all j
  have := long.pos
  generalize (∑ i ∈ range I, π.c i • θ i) (l j) = Δ at tiny slope bottom
  have := loc (T.op (ζ.poly D j - δ • ζ.poly E j - Δ) χ) (ε * s) (by positivity) (thick_top.additive_op t.1 _) (Fin.forall_fin_two.2 ⟨fun N f => ?_, fun N f => ?_⟩) M lies
  · rw [map_sub _ _ Δ] at this
    have sum {c} (k : |T.op Δ χ M| ≤ c) := sub_le_iff_le_add.1 ((sub_le_sub_left k _).trans ((abs_sub_abs_le_abs_sub ..).trans this))
    exact ⟨sum (slope χ t M), fun z => sum (tiny χ t M z)⟩
  · rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, top (t.mono (by simp)) f.liesOn, zero_sub, abs_neg, mul_assoc]
    exact tiny χ t N (f.liesOn.of_le (l j + 2) fun p q => (min_le_left ..).trans (sub_le_self _ ((lt_min_iff.1 q).2.le.trans (on p (lt_min_iff.1 q).2).1)))
  rw [show ζ.poly D j - δ • ζ.poly E j - Δ = ζ.poly D j - π.upto D I - δ • (ζ.poly E j - π.upto E I) + (π.upto D I - δ • π.upto E I - Δ) by module, map_add, LinearMap.add_apply,
    Pi.add_apply, bottom (t.mono (by simp)) f.liesOn, add_zero, ← mul_one (ε * s)]
  exact tail t (f.liesOn.mono fun p _ => (min_le_left ..).trans (by have : 0 ≤ S.F.z p := S.F.nonneg p; dsimp [F]; linarith))

theorem exists_cone (pa : 0 ≤ a) (pε : 0 < ε) : ∃ η > 0, ∀ I : ℕ, ∃ A ≥ (1 : ℝ), ∀ᶠ T in S.F.theories, ∀ s, IsLong S.F S.τ S.W S.D Empty.elim S.K T s → Layered T S.L S.C → HasBoundedSlopeImage T S.K →
    T.Dom s u → s * A ^ 2 ≤ 1 → ∀ᶠ j in atTop, NormOn T (T.LiesOn (S.deep (l j))) (ζ.poly D j - π.upto D I - δ • (ζ.poly E j - π.upto E I)) (η * s) →
      NormOn T (fun _ => True) (ζ.poly D j - δ • ζ.poly E j) (a * s) → ∀ χ, T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn G M →
        |T.op (ζ.poly D j - δ • ζ.poly E j) χ M| ≤ s * (ε * T.mass M + S.K * a * T.mass (T.cone (A • u) M)) := by
  have pK := S.K_pos
  have pη : 0 < ε / 2 / S.K / (2 ^ S.F.C) ^ 2 := by positivity
  refine ⟨_, pη, fun I => ?_⟩
  obtain ⟨b, pb, slope⟩ := exists_slope pδ x y du low linear late h cG on I pη
  obtain ⟨A, one, l₁, l₂⟩ := ((eventually_ge_atTop 1).and (((tendsto_const_div_atTop_nhds_zero_nat b).eventually_le_const (show 0 < ε / 2 / S.K by positivity)).and
    ((tendsto_const_div_atTop_nhds_zero_nat a).eventually_le_const (show 0 < ε / 2 / S.K by positivity)))).exists
  refine ⟨A, mod_cast one, ?_⟩
  filter_upwards [slope, price_eventually_theory_constants_eq S.F, S.F.rich ((eventually_nef (Y := whole P) cG).and (eventually_nef ((whole P).sup_mem cG (zero_mem _))))] with T slope price concavity s long layers quiet dom big
  filter_upwards [slope s long layers] with j slope tail norm χ t M lies
  have ps := long.pos; have := T.mass_nonneg M
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, A ≤ k ∧ k ≤ 1 / (A * s) := ⟨_, Nat.le_floor ((le_div_iff₀ (by positivity)).2 (by linarith)), Nat.floor_le (by positivity)⟩
  have pk : 0 < k := by omega
  obtain ⟨n, slope, pn⟩ := (((tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat (A : ℝ), (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩).eventually
    (slope tail)).and (eventually_gt_atTop 0)).exists
  refine (quiet (Z := (k * A : ℝ) • u) (b := ε / 2 / S.K * s) concavity (smul_nonneg (by positivity) ((smul_nonneg pδ.1.le y.2.1).trans low))
    ((dom.smul (abs_of_nonneg (by positivity)).le).mono (by grw [hi]; apply le_of_eq; field_simp)) pk pn (by positivity)
    ⟨thick_top.additive_op t.1 _, show 0 ≤ a * s * 1 by positivity, fun m => norm t m⟩ (fun N on => (slope χ t N on).1.trans ?_) lies).trans ?_
  · have := slope_nonneg (T := T) (δ := A / n) (M := N) (z := u)
    rw [smul_smul, show ((n * k : ℕ) : ℝ)⁻¹ * (k * A) = A / n by push_cast; field_simp, mass_cone_eq (by positivity), price.2]
    grw [(div_le_iff₀ (by positivity)).1 l₁]; apply le_of_eq; field_simp
  rw [smul_smul, inv_mul_cancel_left₀ (by positivity), mul_add (a * s * 1), show a * s * 1 * (T.mass M / k) = a / k * s * T.mass M by ring]
  grw [← lo, l₂]; apply le_of_eq; field_simp; ring

end

theorem pulls_thin (δ : ℝ) : Pulls (thin (P := P) δ) := Pulls.fst.line (Submodule.smul_mem _ δ⁻¹ unit_snd)

theorem Class.IsThin.mono {H Z H' Z'} (h : ζ.IsThin V H Z κ) (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) : ζ.IsThin V H' Z' κ := fun δ mem R one ε pε => by
  obtain ⟨A, pA, B, N₀, h⟩ := h δ mem R one ε pε
  refine ⟨A, pA, B, max N₀ 0, fun Y _ σ s => ?_⟩
  filter_upwards [h Y σ s, (Set.toFinite {1, δ}).eventually_all.2 fun θ _ => (eventually_nef (Y := whole Y) (s (pulls_thin θ x))).and (eventually_nef (Y := whole Y) (s (pulls_thin θ y)))]
    with T h more fit N big nef
  refine h fit N (max_le_iff.1 big).1 fun θ i => ⟨by convert add_mem (nef θ i).1 (more θ i).1 using 1; ext; simp, ?_⟩
  convert add_mem (nef θ i).2 (T.Nef.smul_mem (mul_nonneg (a := θ) (by obtain rfl | rfl := i; exacts [zero_le_one, mem.1.le]) (max_le_iff.1 big).2) (more θ i).2) using 1
  ext; dsimp; ring

omit [Divisors P] in
theorem normOn_sub {T : Sheaves P} {S θ ξ b} (h : NormOn T S θ a) (k : NormOn T S ξ b) (p : 0 ≤ δ) : NormOn T S (θ - δ • ξ) (a + δ * b) := fun c χ t M m => by
  grw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_sub, abs_mul, abs_of_nonneg p, h t m, k t m]; apply le_of_eq; ring

set_option maxHeartbeats 800000 in
theorem isThin_of {F : Setup (whole (Up P))} {τ Z u} {W : P → ℝ} {π} {ξ : ℕ → Class P} (dim : F.C = κ.C) (band : IsBand (whole _) F.z (W ∘ down)) (dτ : τ ∈ (whole _).Div)
    (v : ζ.IsValid m) (cV : IsConvex (-V)) (le : ∀ p, 2 * V p ≤ W p) {z : P → ℝ} (ez : F.z = z ∘ down)
    (dom : ∀ v ∈ ({u, F.z, W ∘ down ⊔ 0, point (V ∘ down) coord} : Set _), (whole _).Dominates Z v) (exact : ζ.IsExact V (F.H ∘ Inert.of) (Z ∘ Inert.of) κ m B)
    (linear : (ζ.pull down).IsLinear F.z (W ∘ down) l) (late : ∀ j, j ≤ l j)
    (patches : ∀ i, IsPatch ⟨wider F, τ, _, point (V ∘ down) coord, κ.K, κ.K, κ.layers, band, dτ, one_pos.trans_le κ.one_le, one_pos.trans_le κ.one_le⟩ π m i)
    (rest : ∀ I, (ξ I).IsValid m ∧ ∀ D j, ((ξ I).pull down).poly D j = (ζ.pull down).poly D j - π.upto D I)
    (tail : ∀ ε > 0, ∃ I, ∀ᶠ T in F.theories, ∀ t, IsLong F τ (W ∘ down) (point (V ∘ down) coord) (fun _ : Unit => u) κ.K T t →
      ∀ᶠ j in atTop, NormOn T (T.LiesOn (W ∘ down - (l j : ℝ) • F.z)) (((ξ I).pull down).poly (point (V ∘ down) coord) j) (ε * t)) :
    ζ.IsThin V (F.H ∘ Inert.of) (Z ∘ Inert.of) κ := fun δ mem R one ε pε => by
  have pδ := mem.1; have pR := inv_pos.2 (one_pos.trans_le one)
  have dD := point_div (Pulls.fst.div (div_of_concave cV)) unit_snd
  let D (θ : ℝ) := point (V ∘ Prod.fst) Prod.snd ∘ thin θ ∘ Inert.out
  have part θ : D θ ∈ (whole _).Div ∧ 0 ≤ D θ ∧ D θ ≤ W ∘ down ⊔ 0 := ⟨((pulls_thin θ).comp .out).div dD, fun _ => le_max_right .., fun x => by
    have := le (down x); show max (min _ (V (down x))) 0 ≤ max (W (down x)) 0; clear * - this; grind⟩
  have cU : IsConvex (coord (P := P) ⊔ 0) := (IsConvex.of_unit unit_coord).max .zero
  obtain ⟨η, pη, main⟩ := exists_cone (E := D δ) (G := δ • V ∘ down - coord ⊔ 0) (a := 2 * |B|) (ε := ε / R ^ (m + 1)) (h := patches) mem (part 1) (part δ) (Space.mem_div cU)
    (fun x => (le_inv_mul_iff₀ pδ).1 (max_le (min_le_of_left_le (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))) (mul_nonneg (by positivity) (le_max_right ..))))
    linear late (((pulls_down cV).const_mul pδ.le |>.add cU).congr fun _ => by dsimp; ring) (fun x (q : 0 < δ * V (down x) - max (coord x) 0) => by
      have pos : 0 < V (down x) := pos_of_mul_pos_right (q.trans_le (sub_le_self _ (le_max_right ..))) pδ.le
      have := And.intro (le (down x)) (mul_le_of_le_one_left pos.le mem.2)
      show δ * V (down x) - max (coord x) 0 ≤ W (down x) ∧ max (min (1⁻¹ * coord x) (V (down x))) 0 = δ * max (min (δ⁻¹ * coord x) (V (down x))) 0
      rw [mul_max_of_nonneg _ _ pδ.le, mul_min_of_nonneg _ _ pδ.le, mul_inv_cancel_left₀ pδ.ne', mul_zero]
      generalize δ * V (down x) = y at q this; clear * - q this pos; grind) (by positivity) (by positivity)
  obtain ⟨I, tail⟩ := tail _ (half_pos pη)
  obtain ⟨A, big, main⟩ := main I
  have both θ : ∀ᶠ T in (whole (Up P)).rich, Fit κ T → (1 : ℝ) • T.H - (F.H ∘ Inert.of) ∘ thin θ ∘ Inert.out ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • (Z ∘ Inert.of) ∘ thin θ ∘ Inert.out ∈ T.Nef →
      ∀ᶠ j in atTop, NormOn T (T.LiesOn (W ∘ down - (l j : ℝ) • F.z)) ((ζ.pull down).poly (D θ) j - π.upto (D θ) I) (η / 2 / N) ∧
        NormOn T (fun _ => True) ((ζ.pull down).poly (D θ) j) (|B| / N) := by
    have s := (pulls_thin (P := P) θ).comp .out
    filter_upwards [exact _ _ s, s.long F dim dτ dom tail, (rest I).1.push s dD le_sup_right] with T exact tail eq fit a N big b
    obtain ⟨tail, long⟩ := tail fit 1 le_rfl a N big b
    filter_upwards [exact fit 1 le_rfl a N big b, tail _ long] with j exact tail
    refine ⟨fun c χ t M on => ?_, exact.mono (by grw [one_pow, mul_one, ← le_abs_self])⟩
    have := (congrArg (|· M|) (eq j (inv_pos.2 one_pos) t)).ge.trans (tail (Push.isTest.2 t) (M := M) (by rw [Push.liesOn_comp]; rw [ez] at on ⊢; exact on))
    conv_lhs at this => rw [inv_one, one_pow, one_smul]
    rw [← (rest I).2]; exact this
  refine ⟨R⁻¹ * A, by positivity, R ^ (m + 1) * (κ.K * (2 * |B|)), max (A ^ 2) δ⁻¹, fun Y _ σ s => ?_⟩
  filter_upwards [s.long F dim dτ dom ((main.filter_mono Infinity.True.Wall.theories_wider).and (F.rich ((both 1).and (both δ)))),
    (Set.toFinite {1, δ}).eventually_all.2 fun θ _ => (eventually_nef (Y := whole Y) (s (pulls_thin θ (Pulls.of (dom u (.inl rfl)).convex)))).and
      (v.push s ((pulls_thin θ).div dD) fun _ => le_max_right ..)] with T h rich fit N large nef domU
  obtain ⟨l₁, l₂⟩ := max_le_iff.1 large
  have bigN := (one_le_pow₀ big).trans l₁
  obtain ⟨⟨main, thick, slim⟩, long⟩ := h fit R one (by simpa [thin, Function.comp_def] using (nef 1 (.inl rfl)).1) N bigN (by simpa [thin, Function.comp_def] using (nef 1 (.inl rfl)).2)
  let p := Push.inert T σ pR
  replace fit := p.fit_directImage fit
  have above θ (i : θ ∈ ({1, δ} : Set ℝ)) (pos : 0 < θ) : p.map ((1 : ℝ) • p.H - (F.H ∘ Inert.of) ∘ thin θ ∘ Inert.out) ∈ T.Nef ∧ p.map (p.H - (θ * N) • (Z ∘ Inert.of) ∘ thin θ ∘ Inert.out) ∈ T.Nef := by
    simp only [map_sub, map_smul, Push.map_H, show ∀ f : P × ℝ → ℝ, p.map (f ∘ thin θ ∘ Inert.out) = R⁻¹ • f ∘ thin θ ∘ σ from fun _ => rfl]
    refine ⟨by convert T.Nef.smul_mem pR.le (nef θ i).1 using 1; ext; dsimp; field_simp, ?_⟩
    convert add_mem (nef θ i).2 (T.Nef.smul_mem (mul_nonneg (a := θ * N) (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ one))) (rich θ i).1) using 1
    ext; dsimp; ring
  filter_upwards [main _ ⟨long.1, long.2, long.3, long.4, long.5, long.6, long.7, nofun⟩ fit.layered fit.quiet
      (Push.dom.2 ((domU.smul ((abs_of_pos pR).trans_le (inv_le_one_of_one_le₀ one))).mono (one_mul _).le)) (inv_mul_le_one_of_le₀ l₁ (by positivity)),
    thick fit (above 1 (.inl rfl) one_pos).1 _ (by simpa) (above 1 (.inl rfl) one_pos).2,
    slim fit (above δ (.inr rfl) pδ).1 _ ((inv_le_iff_one_le_mul₀' pδ).1 l₂) (above δ (.inr rfl) pδ).2] with j main x y χ t M on
  have := main ((normOn_sub x.1 y.1 pδ.le).mono (le_of_eq (by field_simp; ring))) ((normOn_sub x.2 y.2 pδ.le).mono (le_of_eq (by field_simp; ring))) χ (Push.isTest.2 t) M
    (Push.liesOn_comp ▸ on)
  have eq θ i : p.sheaves.op ((ζ.pull down).poly (D θ) j) χ M = R⁻¹ ^ (m + 1) * T.op ((ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ thin θ ∘ σ) j) χ M :=
    congrFun ((rich θ i).2 j pR t) M
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  replace this := mul_le_mul_of_nonneg_left this (abs_nonneg (R ^ (m + 1) * N))
  rw [← abs_mul, abs_of_pos (a := R ^ (m + 1) * N) (by positivity), eq 1 (.inl rfl), eq δ (.inr rfl)] at this
  refine le_of_eq_of_le (congrArg _ (by rw [inv_pow]; field_simp)) (this.trans_eq ?_)
  rw [show (Push.inert T σ pR).map (coord ⊔ 0) = R⁻¹ • Line.pt ∘ σ from rfl, smul_smul, mul_comm A]
  generalize T.mass (T.cone _ M) = c; field_simp

end FormsAsCovers.Summit.Exact
