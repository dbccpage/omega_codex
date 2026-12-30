import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.MapPairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.DeepBandEdges

noncomputable section
namespace FormsAsCovers.Summit.Exact.Slope
open Filter Topology Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X)
open Steady (Weak)
variable {Y ι : Type} {T : Sheaves Y} {κ : TheoryConstantsCost} {z Z G G' u v : Y → ℝ} {θ ξ Θ : Tests.Poly Y} {a b r : ℝ}

def slopeBoundConstant (T : Sheaves Y) : ℝ := 8 * T.price 1 * (1 + T.cost 1) * T.cost 1

theorem slopeBoundConstant_pos (T : Sheaves Y) : 0 < slopeBoundConstant T := by have := T.cost_cut_constant_pos le_rfl; unfold slopeBoundConstant Sheaves.price; positivity

def IsBoundedBySlope (T : Sheaves Y) (Z : Y → ℝ) (θ : Tests.Poly Y) (a : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] 0, ∀ χ M, T.IsTest (fun _ => True) 1 χ → |T.op θ χ M| ≤ a * (slopeBoundConstant T * Near.slope T δ M Z)

def NormThin (T : Sheaves Y) (G : Y → ℝ) (θ : Tests.Poly Y) (a : ℝ) : Prop := ∃ c > (0 : ℝ), NormOn T (T.Kills (c • G)) θ a

theorem op_X_sub_mul {c χ} (t : T.IsTest (fun _ => True) c χ) (du : u ∈ T.Div) (dv : v ∈ T.Div) (Θ M) :
    T.op (X (u - v) * Θ) χ M = T.op (X u * Θ) χ M - T.op (X v * Θ) χ M := by
  simp only [op_mul]; rw [eq_sub_iff_add_eq, ← thick_top.op_X_add (thick_top.additive_op t.1 Θ) trivial (sub_mem du dv) dv, sub_add_cancel]

namespace IsBoundedBySlope

theorem congr (h : IsBoundedBySlope T Z θ a) (le : a ≤ b) (e : ∀ χ M, T.IsTest (fun _ => True) 1 χ → T.op ξ χ M = T.op θ χ M) : IsBoundedBySlope T Z ξ b :=
  Eventually.mono h fun _ h χ M t => e χ M t ▸ (h χ M t).trans (mul_le_mul_of_nonneg_right le (mul_nonneg (slopeBoundConstant_pos T).le slope_nonneg))

theorem mono (h : IsBoundedBySlope T Z θ a) (le : a ≤ b) : IsBoundedBySlope T Z θ b := h.congr le fun _ _ _ => rfl

theorem add (h : IsBoundedBySlope T Z θ a) (k : IsBoundedBySlope T Z ξ b) : IsBoundedBySlope T Z (θ + ξ) (a + b) := (Eventually.and h k).mono fun _ h χ M t => by
  grw [map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, h.1 χ M t, h.2 χ M t, add_mul]

theorem smul (h : IsBoundedBySlope T Z θ a) (c : ℝ) : IsBoundedBySlope T Z (c • θ) (|c| * a) := Eventually.mono h fun _ h χ M t => by
  grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, h χ M t, mul_assoc]

theorem sub (h : IsBoundedBySlope T Z θ a) (k : IsBoundedBySlope T Z ξ b) : IsBoundedBySlope T Z (θ - ξ) (a + b) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem sum {θ : ι → Tests.Poly Y} {a : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, IsBoundedBySlope T Z (θ i) (a i)) : IsBoundedBySlope T Z (∑ i ∈ s, θ i) (∑ i ∈ s, a i) :=
  (s.eventually_all.2 h).mono fun _ h χ M t => by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_apply, sum_mul]; exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i m => h i m χ M t)

end IsBoundedBySlope

theorem NormThin.of_le (h : NormThin T G θ a) (p : 0 < r) (le : ∀ y, 0 < G' y → G' y ≤ r * G y) : NormThin T G' θ a :=
  let ⟨c, pc, h⟩ := h
  ⟨c / r, by positivity, fun _ _ t _ k => h t (T.kills_mono k fun y q => by
    show c / r * G' y ≤ c * G y
    grw [le y (pos_of_mul_pos_right q (by positivity))]; apply le_of_eq; field_simp)⟩

theorem normThin_of_top (h : NormOn T (fun _ => True) θ a) : NormThin T G θ a := ⟨1, one_pos, fun _ _ t _ _ => h t trivial⟩

theorem NormThin.isBoundedBySlope_of_normThin (h : NormThin T v Θ a) (fit : Fit κ T) (e : T.Eff v) (eZ : T.Eff Z) (pa : 0 ≤ a) (pr : 0 < r) (le : ∀ y, v y ≤ r * Z y) :
    IsBoundedBySlope T Z (X v * Θ) (r * a / 2) := by
  obtain ⟨⟨c, pc, h⟩, R, one, dom⟩ := And.intro h (Sheaves.exists_dom e.1)
  have big : 1 ≤ T.cost 1 := one_le_pow₀ (by simp)
  have : 0 < T.price 1 := pow_pos (T.cost_cut_constant_pos le_rfl) _
  filter_upwards [Ioc_mem_nhdsGT (mul_pos pc pr), Ioc_mem_nhdsGT (show 0 < 2 * r / R by positivity)] with δ ⟨pδ, small⟩ ⟨_, less⟩ χ M t
  have pη : 0 < δ / (2 * r) := by positivity
  have d : T.Dom 1 _ := (dom.smul (abs_of_pos pη).le).mono (by grw [less]; apply le_of_eq; field_simp)
  have f := eff_smul e pη.le; have := slope_nonneg (T := T) (δ := δ) (M := M) (z := Z)
  refine le_of_mul_le_mul_left ((abs_mul_le_cone h e pη d t (T.kills_mono (T.kills_cone f M) fun y _ => ?_)).trans ?_) pη
  · have : 0 ≤ v y := e.2 y
    dsimp; grw [small]; apply le_of_eq; field_simp
  grw [fit.rules.mass_cone f (eff_smul eZ pδ.le) (fun y => by dsimp; grw [le y]; apply le_of_eq; field_simp), d.neg.mass_le le_rfl, mass_cone_eq pδ, slopeBoundConstant,
    ← le_mul_of_one_le_right (a := 8 * T.price 1 * (1 + T.cost 1)) (by positivity) big, ← show (4 : ℝ) ≤ 8 by norm_num]
  apply le_of_eq; field_simp; ring

variable [Divisors Y]

theorem eventually_slants (dv : v ∈ (whole Y).Div) (dZ : Z ∈ (whole Y).Div) (pr : 0 < r) (le : ∀ y, |v y| ≤ r * Z y) :
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ {Θ a}, 0 ≤ a → NormThin T (|v ·|) Θ a → IsBoundedBySlope T Z (X v * Θ) (r * a) := by
  filter_upwards [eventually_eff dv, eventually_eff (neg_mem dv), eventually_div dZ] with T x y dZ fit Θ a pa h
  have one {w} (e : T.Eff (w ⊔ 0)) (eq : ∀ y, |w y| = |v y|) : IsBoundedBySlope T Z (X (w ⊔ 0) * Θ) (r * a / 2) :=
    have low y : max (w y) 0 ≤ |v y| := eq y ▸ max_le (le_abs_self _) (abs_nonneg _)
    (h.of_le one_pos fun y _ => (low y).trans (one_mul _).ge).isBoundedBySlope_of_normThin fit e ⟨dZ, fun y => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (le y)) pr⟩ pa pr fun y => (low y).trans (le y)
  refine ((one x fun _ => rfl).sub (one y fun _ => abs_neg _)).congr (add_halves _).le fun χ M t => ?_
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, ← op_X_sub_mul t x.1 y.1, show v ⊔ 0 - -v ⊔ 0 = v from posPart_sub_negPart v]

theorem eventually_patches {k : Y → ℝ} (du : u ∈ (whole Y).Div) (dv : v ∈ (whole Y).Div) (dk : k ∈ (whole Y).Div) (dZ : Z ∈ (whole Y).Div) (pk : 0 ≤ k) (pr : 0 < r)
    (lu : ∀ y, |u y| ≤ Z y) (lv : ∀ y, |v y| ≤ Z y) (close : ∀ y, 0 < k y → |u y - v y| ≤ r * Z y) :
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ {Θ Θ' a b c}, 0 ≤ a → 0 ≤ b → 0 ≤ c → NormOn T (fun _ => True) Θ a → NormThin T (fun y => |u y| - k y) Θ b →
      NormThin T (fun y => |v y| - k y) Θ' b → NormThin T (fun y => min |v y| (k y)) (Θ - Θ') c → IsBoundedBySlope T Z (X u * Θ - X v * Θ') (r * a + 2 * b + c) := by
  let clip (u : Y → ℝ) := u ⊓ k ⊔ -k
  have div {u} (d : u ∈ (whole Y).Div) : clip u ∈ (whole Y).Div := sup_div (inf_div d dk) (neg_mem dk)
  have size u y : |clip u y| = min |u y| (k y) ∧ |(u - clip u) y| = max (|u y| - k y) 0 := by
    have : 0 ≤ k y := pk y
    dsimp [clip]; generalize u y = a, k y = b at this; clear * - this; grind
  have edge {u} (d : u ∈ (whole Y).Div) (le : ∀ y, |u y| ≤ Z y) := eventually_slants (κ := κ) (sub_mem d (div d)) dZ one_pos fun y => by
    rw [(size u y).2, one_mul]; exact (max_le (sub_le_self _ (pk y)) (abs_nonneg _)).trans (le y)
  filter_upwards [edge du lu, edge dv lv, eventually_slants (κ := κ) (div dv) dZ one_pos fun y => by grw [(size v y).1, one_mul, min_le_left, lv],
    eventually_slants (κ := κ) (sub_mem (div du) (div dv)) dZ pr fun y => by
      have := And.intro (And.intro (pk y) (close y)) (mul_nonneg pr.le ((abs_nonneg _).trans (lu y)))
      dsimp [clip] at this ⊢; generalize u y = a, v y = b, k y = c, r * Z y = d at this; clear * - this; grind,
    eventually_div du, eventually_div dv, eventually_div (div du), eventually_div (div dv)] with T e₁ e₂ core weight d₁ d₂ d₃ d₄ fit Θ Θ' a b c pa pb pc norm x y z
  refine ((((e₁ fit pb (x.of_le one_pos ?_)).sub (e₂ fit pb (y.of_le one_pos ?_))).add (core fit pc (z.of_le one_pos fun y _ => by rw [(size v y).1, one_mul]))).add
    (weight fit pa (normThin_of_top norm))).congr (le_of_eq (by ring)) fun χ M t => ?_
  iterate 2 exact fun y => by rw [(size _ y).2, one_mul]; exact fun p => max_le le_rfl (by simpa using p : 0 < _ - k y).le
  simp only [mul_sub, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, op_X_sub_mul t d₁ d₃, op_X_sub_mul t d₂ d₄, op_X_sub_mul t d₃ d₄]
  ring

omit [Divisors Y] in
theorem exists_points {S : Y → Prop} {Q : (Y → ℝ) → Prop} (h : ∀ U : Ultrafilter Y, (∀ᶠ y in U, S y) → ∃ E, Q E ∧ z ≤ᶠ[U] E) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → Y → ℝ), (∀ i, Q (E i)) ∧ ∀ y, S y → z y ≤ ∑ i, max (E i y) 0 := by
  obtain ⟨s, cov⟩ : ∃ s : Finset (Subtype Q), ∀ y, S y → ∃ i ∈ s, z y ≤ i.1 y := by
    by_contra! no
    choose p pos lt using no
    obtain ⟨E, q, l⟩ := h ((Ultrafilter.of atTop).map p) (univ_mem' (f := (Ultrafilter.of _).1) pos)
    obtain ⟨s, a, b⟩ := ((eventually_map.1 l).and (Ultrafilter.of_le _ (eventually_ge_atTop {⟨E, q⟩}))).exists
    exact (lt s _ (singleton_subset_iff.1 b)).not_ge a
  exact ⟨s, inferInstance, (·.1.1), (·.1.2), fun y m => let ⟨i, a, b⟩ := cov y m
    (le_max_of_le_left b).trans (single_le_sum (f := fun i : s => max (i.1.1 y) 0) (fun _ _ => le_max_right ..) (mem_univ ⟨i, a⟩))⟩

variable {𝓣 : Filter (Sheaves Y)} (rich : 𝓣 ≤ (whole Y).rich) (fit : ∀ᶠ T in 𝓣, Fit κ T) (pa : 0 < a)
include rich fit pa

theorem slants_of_weak [Fintype ι] {f : ι → Y → ℝ} {Q : ι → Tests.Poly Y} (dv : v ∈ (whole Y).Div) (dZ : Z ∈ (whole Y).Div) (pv : 0 ≤ v) (le : v ≤ Z) (pr : 0 ≤ r)
    (low : ∀ y, v y ≤ r * z y) (div : ∀ k, v * f k ∈ (whole Y).Div) (norm : ∀ k, ∃ A ≥ 0, ∀ᶠ T in 𝓣, NormOn T (fun _ => True) (Q k) A)
    (h : ∀ U : Ultrafilter Y, (∀ᶠ y in U, 0 < v y) → ∃ t : ι → ℝ, Weak a 𝓣 U z z (∑ k, t k • Q k) ∧
      ∀ ε > 0, ∃ E ∈ (whole Y).Div, z ≤ᶠ[U] E ∧ ∀ y, 0 < z y → 0 < E y → ∀ k, |f k y - t k| ≤ ε) :
    ∀ᶠ T in 𝓣, IsBoundedBySlope T Z (∑ k, X (v * f k) * Q k) (3 * a) := by
  choose A pA norm using norm
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt pa (∑ k, A k)
  obtain ⟨J, _, E, good, cover⟩ := exists_points (z := z) (S := fun y => 0 < v y) (Q := fun E => E ∈ (whole Y).Div ∧ ∃ t : ι → ℝ,
      (∀ᶠ T in 𝓣, ∀ χ, T.IsTest (fun _ => True) 1 χ → T.IsTest (T.LiesOn (z ⊓ E)) ((a + a) * 1) (T.op (∑ k, t k • Q k) χ)) ∧ ∀ y, 0 < z y → 0 < E y → ∀ k, |f k y - t k| ≤ ε) fun U on => by
    obtain ⟨t, weak, near⟩ := h U on
    obtain ⟨⟨E, d, l, weak⟩, G, e, m, near⟩ := And.intro (weak a pa) (near ε pε)
    exact ⟨E ⊓ G, ⟨inf_div d e, t, weak.mono fun T h χ x => (h 1 χ (x.mono (by simp))).mono fun _ on => on.mono fun _ _ => min_le_min_left _ (min_le_left ..),
      fun y p q => near y p (lt_min_iff.1 q).2⟩, (l.and m).mono fun _ => le_min_iff.2⟩
  choose dE t bound close using good
  obtain ⟨w, hw, sum⟩ := exists_parts (F := fun i => r • (E i ⊔ 0)) univ (fun _ => by divisor) (fun _ => smul_nonneg pr le_sup_right) dv pv fun y => by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, ← mul_sum]
    exact (le_or_gt _ 0).elim (·.trans (by positivity)) fun q => by grw [← cover y q, low]
  choose dw pw lw using hw
  replace lw i y : w i y ≤ r * min (z y) (max (E i y) 0) := by grw [lw i y, mul_min_of_nonneg _ _ pr]; exact min_le_min_right _ (low y)
  have pos {i y} (q : 0 < w i y) : 0 < z y ∧ 0 < E i y := by simpa using pos_of_mul_pos_right (q.trans_le (lw i y)) pr
  obtain ⟨x, hx⟩ : ∃ x : ι → Y → ℝ, ∀ k, x k = v * f k - ∑ i, t i k • w i := ⟨_, fun _ => rfl⟩
  have dx k : x k ∈ (whole Y).Div := by have := div k; rw [hx]; divisor
  have error k := eventually_slants (κ := κ) (dx k) dZ pε fun y => by
    have e : x k y = ∑ i, (f k y - t i k) * w i y := by simp only [hx, sub_mul, sum_sub_distrib, ← mul_sum]; rw [← Finset.sum_apply y _ w, sum]; simp; ring
    grw [e, abs_sum_le_sum_abs, ← le y, ← sum, Finset.sum_apply, mul_sum]
    refine sum_le_sum fun i _ => (show 0 ≤ w i y from pw i y).eq_or_lt.elim (fun z => by simp [← z]) fun q => ?_
    grw [abs_mul, close i y (pos q).1 (pos q).2, abs_of_pos q]
  filter_upwards [fit, rich (eventually_all.2 error), eventually_all.2 norm, rich (sum_abs_op_le (C := κ.C) (K := κ.K) dZ dw pw (sum ▸ le)),
    rich (eventually_all.2 fun i => eventually_div (dw i)), rich (eventually_all.2 fun k => eventually_div (dx k)), eventually_all.2 bound] with T fit error norm main dw dx bound
  filter_upwards [(IsBoundedBySlope.sum (s := univ) fun k _ => error k fit (pA k) (normThin_of_top (norm k))).mono (b := a) (by rw [← mul_sum]; linarith), main fit.rules] with δ error main χ M test
  replace main := main (fun i => T.op (∑ k, t i k • Q k) χ) ((a + a) * 1) M (by positivity) (fun _ => thick_top.exists_op test _) fun i =>
    (bound i χ test).mono fun N on => on.of_le r fun y q => by simpa [(pos q).2.le] using lw i y
  have split k : T.op (X (v * f k) * Q k) χ M = T.op (X (x k) * Q k) χ M + ∑ i, t i k * T.op (X (w i)) (T.op (Q k) χ) M := by
    obtain ⟨c, h⟩ := thick_top.exists_op test (Q k)
    rw [← eq_sub_iff_add_eq.1 (hx k), op_mul, op_mul, thick_top.op_X_add h.additive trivial (dx k) (by divisor), op_X_sum h _ (fun _ => by divisor)]
    simp only [thick_top.op_X_smul h trivial (dw _)]
  rw [show T.op (∑ k, X (v * f k) * Q k) χ M = T.op (∑ k, X (x k) * Q k) χ M + ∑ i, T.op (X (w i)) (T.op (∑ k, t i k • Q k) χ) M by
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, split, sum_add_distrib]; rw [sum_comm]; simp]
  have := T.cost_cut_constant_pos le_rfl; have : 0 < T.price 1 := pow_pos this _
  have := slope_nonneg (T := T) (δ := δ) (M := M) (z := Z)
  grw [abs_add_le, error χ M test, abs_sum_le_sum_abs, main, show (6 : ℝ) ≤ 8 by norm_num]
  apply le_of_eq; unfold slopeBoundConstant; ring

theorem normThin_of_weak {A : Y → ℝ} (up : IsConvex A) (dn : IsConvex (-A)) (e : A ⊔ 0 = z) (dG : G ∈ (whole Y).Div)
    (h : ∀ U : Ultrafilter Y, (∀ᶠ y in U, 0 < z y ∧ 0 < G y) → Weak a 𝓣 U z z θ) : ∀ᶠ T in 𝓣, ∀ {r s b : ℝ}, 0 ≤ r → 0 < s → 0 ≤ b → T.Dom s (r • z) →
      (∀ᶠ δ in 𝓝[>] 0, ∀ {χ M}, T.IsTest (fun _ => True) 1 χ → T.LiesOn G M → |T.op θ χ M| ≤ b * Near.slope T δ M (r • z)) → NormThin T G θ (κ.K * (κ.K * (a + a) + b * s)) := by
  subst e
  obtain ⟨J, _, E, good, cover⟩ := exists_points (z := A ⊔ 0) (S := fun y => 0 < (A ⊔ 0) y ∧ 0 < G y) fun U on => (h U on a pa).imp fun _ h => ⟨And.intro h.1 h.2.2, h.2.1⟩
  choose dE bound using good
  have dA := Space.mem_div (Y := whole Y) up; have := κ.one_le
  obtain ⟨D, hD, sum⟩ := exists_parts (Y := whole Y) (D := A ⊔ 0) (F := fun i : Option J => i.elim (A ⊔ 0 - ∑ i, E i ⊔ 0) E ⊔ 0) univ (by rintro (_ | i) <;> dsimp <;> divisor)
    (fun _ => le_sup_right) (by divisor) le_sup_right (by rw [Fintype.sum_option, ← sub_le_iff_le_add]; exact le_sup_left)
  choose dD pD le using hD
  replace le {i y} (q : 0 < D i y) := (le_min_iff.1 (le i y)).imp_right fun h => (le_max_iff.1 h).resolve_right q.not_ge
  filter_upwards [fit, eventually_all.2 bound, rich (eventually_nef (Y := whole Y) dn), rich (eventually_nef ((whole Y).sup_mem dn (zero_mem _))), rich (eventually_eff dA),
    rich (eventually_eff dG), rich (eventually_all.2 fun i => (eventually_div (dD i)).and (Space.eventually_inf (dD i) dG))] with T fit bound n₁ n₂ ez eG parts r s b pr ps pb dom slope
  obtain ⟨R, one, small⟩ := Sheaves.exists_dom eG.1
  have pR := inv_pos.2 (one_pos.trans_le one)
  refine ⟨_, pR, normOn_of_one fun χ t M kills => ?_⟩
  have on {N} (i : Inherits T M N) : T.LiesOn G N := liesOn_sup_zero ▸ (i (eff_smul eG pR.le).2 ((small.smul (abs_of_pos pR).le).mono inv_mul_le_one)
    (T.kills_mono kills fun _ _ => mul_le_mul_of_nonneg_left (le_max_left ..) pR.le)).liesOn.of_smul
  have add := thick_top.additive_op t.1 θ
  refine fit.rules.abs_le (smul_nonneg pr le_sup_right) dom ps add (by positivity) pb (fun N i z => ?_)
    (slope.mono fun _ h N i => le_add_of_nonneg_of_le (mul_nonneg (by positivity) (T.mass_nonneg N)) (h t (on i)))
  refine (fit.thick ez).2 n₁ n₂ (liesOn_sup_zero ▸ z.of_smul) (thick_top.exists_op t θ).choose_spec (by positivity) fun l =>
    ⟨_, inferInstance, D, fun i => ⟨(parts i).1, pD i⟩, sum.le, by simp [sum], ?_⟩
  rintro (_ | k) L lies j
  · have z := ((parts _).2 L lies (on fun _ a b c => j a b (i a b c))).mass_eq fun y => not_lt.1 fun q =>
      have ⟨q, g⟩ := lt_min_iff.1 q
      (cover y ⟨q.trans_le (le q).1, g⟩).not_gt (by simpa using q.trans_le (le q).2)
    simp [add.zero trivial z, z]
  simpa using (bound k 1 χ (t.mono (by simp))).le (lies.mono fun y q => le_min (le q).1 (le q).2)

end FormsAsCovers.Summit.Exact.Slope
