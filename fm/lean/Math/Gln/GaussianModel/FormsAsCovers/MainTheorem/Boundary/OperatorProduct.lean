import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Boundary
open Filter Topology Transport Layers Layers.Family
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Tests.Sheaves (thick_top)
open FormsAsCovers.Near (NormOn slope_nonneg eff_smul)
open FormsAsCovers.Near.Copy (whole)
open Fibres (derive polars)
open FormsAsCovers.Summit.Exact (point modelConstantsCost Pulls NormLocal)

variable {P : Type} {T : Sheaves P} {C U u z V : P → ℝ} {θ ξ : Tests.Poly P} {a a' b c e e' g g' w : ℝ}

namespace Long

variable (T C U a e g) in
def Leans (θ : Tests.Poly P) : Prop := ∃ μ, NormLocal T C (θ - μ) a e ∧ NormOn T (fun _ => True) (θ - μ) g ∧ NormOn T (fun _ => True) θ g ∧
  ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃c χ⦄ M, T.IsTest (fun _ => True) c χ → |T.op μ χ M| ≤ g * c * FormsAsCovers.Near.slope T δ M U

theorem leans_of_norm (h : ∀ ⦃Q c χ⦄, T.IsThick Q → T.IsTest Q c χ → T.IsTest Q (a * c) (T.op θ χ)) (a0 : 0 ≤ a) : Leans T C U a 0 a θ := by
  refine ⟨0, ?_⟩
  rw [sub_zero]
  exact ⟨fun _ _ _ _ _ t on => by simpa using (h (Sheaves.thick_liesOn _) t).le on, fun _ _ t _ m => (h thick_top t).le m, fun _ _ t _ m => (h thick_top t).le m,
    .of_forall fun _ _ _ _ t => by simpa using mul_nonneg (mul_nonneg a0 t.2) slope_nonneg⟩

theorem Leans.smul (c0 : 0 ≤ c) (la : c * a ≤ a') (le : c * e ≤ e') (lg : c * g ≤ g') : Leans T C U a e g θ → Leans T C U a' e' g' (c • θ) := fun ⟨μ, near, rest, all, slope⟩ => by
  have eq θ χ M : |T.op (c • θ) χ M| = c * |T.op θ χ M| := by simp [abs_of_nonneg c0]
  have norm {θ} (h : NormOn T (fun _ => True) θ g) : NormOn T (fun _ => True) (c • θ) g' := fun _ _ t M m => by
    have := t.2; have := T.mass_nonneg M; grw [eq, h t m, ← lg]; linarith
  refine ⟨c • μ, ?_, smul_sub c θ μ ▸ norm rest, norm all, slope.mono fun δ h _ _ M t => ?_⟩
  · intro _ _ _ M t s on
    have := t.2; have := s.2; have := T.mass_nonneg M; grw [← smul_sub, eq, near t s on, ← la, ← le]; linarith
  have := t.2; have := slope_nonneg (T := T) (δ := δ) (M := M) (z := U); grw [eq, h M t, ← lg]; linarith

theorem Leans.mul (a0 : 0 ≤ a') (e0 : 0 ≤ e') (g0 : 0 ≤ g) (g0' : 0 ≤ g') : Leans T C U a e g θ → Leans T C U a' e' g' ξ → Leans T C U (a * a') (a * e' + e * g') (2 * (g * g')) (θ * ξ) := by
  rintro ⟨μ, near, rest, all, slope⟩ ⟨ν, near', rest', all', slope'⟩
  have test {θ g c χ} (h : NormOn T (fun _ => True) θ g) (p : 0 ≤ g) (t : T.IsTest (fun _ => True) c χ) : T.IsTest (fun _ => True) (g * c) (T.op θ χ) :=
    ⟨thick_top.additive_op t.1 θ, mul_nonneg p t.2, fun m => h t m⟩
  have mul θ ξ χ : T.op (θ * ξ) χ = T.op θ (T.op ξ χ) := by rw [map_mul]; rfl
  have norm {θ ξ} (h : NormOn T (fun _ => True) θ g) (k : NormOn T (fun _ => True) ξ g') : NormOn T (fun _ => True) (θ * ξ) (2 * (g * g')) :=
    NormOn.mono (fun _ _ t _ m => by grw [mul, h (test k g0' t) m]; linarith) (le_mul_of_one_le_left (mul_nonneg g0 g0') one_le_two)
  refine ⟨μ * ξ + ν * (θ - μ), ?_⟩
  rw [show θ * ξ - (μ * ξ + ν * (θ - μ)) = (θ - μ) * (ξ - ν) by ring]
  refine ⟨fun c c' χ M t s on => ?_, norm rest rest', norm all all', (slope.and slope').mono fun _ h _ _ M t => ?_⟩
  · grw [mul, near (c := a' * c + e' * c') (test rest' g0' t) ⟨(test rest' g0' t).1.mono (by simp), by have := t.2; have := s.2; positivity, near' t s⟩ on]; linarith
  grw [map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, mul, mul, h.1 M (test all' g0' t), h.2 M (test rest g0 t)]; linarith

theorem leans_of_le {n K} (rules : FormsAsCovers.Near.Rules T n K) (eff : T.Eff u) (more : T.Eff U) (le : u ≤ U) (norm : NormOn T (fun _ => True) θ g) (g0 : 0 ≤ g) :
    Exact.Leans C u T a b e θ → Leans T C U a e (g + 2 * (1 + 2 ^ n) * |b|) θ := fun ⟨μ, near, all, slope⟩ => by
  have big : b ≤ 2 * (1 + 2 ^ n) * |b| := (le_abs_self b).trans (le_mul_of_one_le_left (abs_nonneg b) (by linarith [pow_pos (two_pos (α := ℝ)) n]))
  refine ⟨μ, near, one_smul ℝ μ ▸ (Exact.normOn_sub norm all zero_le_one).mono (by linarith), norm.mono (le_add_of_nonneg_right (by positivity)), ?_⟩
  obtain ⟨R, R0, dom⟩ := ((eventually_gt_atTop 0).and (Sheaves.eventually_dom eff.1)).exists
  filter_upwards [Exact.eventually_scale one_half_pos slope, Ioc_mem_nhdsGT (inv_pos.2 R0)] with δ slope ⟨δ0, small⟩ c χ M t
  obtain rfl | c0 := t.2.eq_or_lt
  · simp [show χ = 0 from funext fun M => by simpa using t.le (M := M) trivial]
  replace slope := slope _ M ((t.smul c⁻¹).of_le (by simp [abs_of_pos c0, c0.ne']))
  rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 c0), inv_mul_le_iff₀ c0] at slope
  replace dom := (dom.smul (show |δ * (1 / 2)| ≤ R⁻¹ by rw [abs_of_pos (by positivity)]; linarith)).mono (inv_mul_le_one (a := R))
  have := slope_nonneg (T := T) (δ := δ) (M := M) (z := U)
  grw [slope, mul_le_mul_of_nonneg_right (le_abs_self b) slope_nonneg, FormsAsCovers.Near.slope,
    rules.mass_cone (eff_smul eff (by positivity)) (eff_smul more δ0.le) (fun p => by have := le p; dsimp; nlinarith), T.mass_twist le_rfl dom.neg.1 dom.neg.2 rfl,
    FormsAsCovers.Near.mass_cone_eq δ0, abs_of_pos (a := δ * _) (by positivity), ← g0, Tests.Objects.cost, rules.const]
  apply le_of_eq; field_simp; ring

variable [Divisors P] {H : (convex P).Convex} {Φ Ψ : DegreeFunctionEnd H} {n : ℕ} {p q r : Tests.Poly P → Prop}

structure Limit (n : ℕ) (p : Tests.Poly P → Prop) (Φ : DegreeFunctionEnd H) : Prop where
  mem : Φ ∈ steady H
  le ⦃f x⦄ : (∀ θ, p θ → |derive H n θ f 0| ≤ x) → |Φ f 0| ≤ x

theorem Limit.of (h : p θ) : Limit n p (derive H n θ) := ⟨derive_mem θ, fun _ _ k => k θ h⟩

theorem Limit.mul (h : Limit n p Φ) (k : Limit n q Ψ) (sub : ∀ θ ξ, p θ → q ξ → r (θ * ξ)) : Limit n r (Φ * Ψ) := ⟨mul_mem h.1 k.1, fun f _ le => h.2 fun θ a => by
  rw [← Module.End.mul_apply, show derive H n θ * Ψ = Ψ * derive H n θ from k.1 _ ⟨_, rfl⟩]
  exact k.2 fun ξ b => by simpa only [mul_comm θ, map_mul] using! le _ (sub θ ξ a b)⟩

theorem Limit.limit {θ : ℕ → _} (h : ∀ᶠ j in atTop, p (c • θ j)) : Limit n p (c • Layers.limit H n θ) := ⟨Subalgebra.smul_mem _ (lifted_mem _) c, fun f _ le => by
  rw [LinearMap.smul_apply, Pi.smul_apply, limit_apply, ← map_smul]
  exact abs_limit_le (h.mono fun _ h => by simpa using le _ h)⟩

variable (z V) in
def support (L : List (P → ℝ)) (n : ℕ) : P → ℝ := (V - n • ends L) ⊓ (V - n • z)

variable {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {S : Scale X} {L : List (P → ℝ)}

theorem dom_of {h : Deg H} (T : Stage Y h) (k : (convex P).Dominates (c • h.1) u) : T.T.Dom c u := by
  have m : u ∈ Deg H := Model.mem_deg_of_dominates (c • h).2 ⟨k.1, k.2⟩
  rw [Tests.Objects.Dom, T.polar]; exact ⟨T.nef.2 ⟨k.1, add_mem (c • h).2 m⟩, T.nef.2 ⟨k.2, sub_mem (c • h).2 m⟩⟩

theorem dom_scaled {F : Family X} {i} (T : Stage Y (F.h i)) (k : F.Dom c u) : T.T.Dom ((F.N i)⁻¹ * c) u := by
  simpa only [inv_smul_smul₀ (F.pos i).ne'] using (dom_of T (k i)).smul (abs_of_pos (inv_pos.2 (F.pos i))).le

variable (z V w S L) in
def IsLean (Φ : S.I → DegreeFunctionEnd S.H) : Prop := ∃ a > 0, ∀ ⦃b⦄ (f : S.Fits b), (∀ υ ∈ L, f.family.Dom w υ⁺) → ∀ e > 0, ∃ g > 0, ∀ᶠ n in atTop, ∀ᶠ i in S.l,
  ∀ ⦃Y : X.Over⦄ (T : Stage Y (f.family.h i)), Limit (Cox.const d 0) (Leans T.T (support z V L n) (ends L) a e g) (Φ i)

theorem IsLean.mul {Φ Ψ} : IsLean z V w S L Φ → IsLean z V w S L Ψ → IsLean z V w S L fun i => Φ i * Ψ i := by
  rintro ⟨a, a0, h⟩ ⟨a', a0', k⟩
  refine ⟨a * a', by positivity, fun b f dom e e0 => ?_⟩
  obtain ⟨g', g0', k⟩ := k f dom (e / 2 / a) (by positivity)
  obtain ⟨g, g0, h⟩ := h f dom (e / 2 / g') (by positivity)
  refine ⟨2 * (g * g'), by positivity, (h.and k).mono fun n h => (h.1.and h.2).mono fun i h Y T => (h.1 T).mul (h.2 T) fun θ ξ x y => ?_⟩
  convert x.mul a0'.le (by positivity) g0.le g0'.le y using 1
  field_simp; norm_num

theorem isLean_prod {ι : Type} {Φ : ι → S.I → DegreeFunctionEnd S.H} : ∀ {l : List ι}, (∀ x ∈ l, IsLean z V w S L (Φ x)) → IsLean z V w S L fun i => (l.map (Φ · i)).prod
  | [], _ => ⟨1, one_pos, fun _ _ _ e e0 => ⟨1, one_pos, .of_forall fun _ => .of_forall fun _ _ T => by
    simpa using Limit.of (H := S.H) (n := Cox.const d 0) ((leans_of_norm (T := T.T) (θ := 1) (by simp) zero_le_one).smul (e' := e) zero_le_one (one_mul 1).le (by linarith) (one_mul 1).le)⟩⟩
  | _ :: _, h => have h := List.forall_mem_cons.1 h; h.1.mul (isLean_prod h.2)

theorem isLean_spare (w0 : 0 < w) (mem : u ∈ L) : IsLean z V w S L fun i => S.N i • derive S.H (Cox.const d 0) (.X u⁺) := by
  obtain ⟨n, price⟩ := Sheaves.price_exists_degreeNormBound_eq_pow (Cox.const d 0)
  refine ⟨w * 2 ^ n, by positivity, fun _ _ dom e e0 => ⟨w * 2 ^ n, by positivity, .of_forall fun _ => .of_forall fun i _ T => ?_⟩⟩
  have N0 := S.pos i
  dsimp only; rw [← map_smul]
  refine .of ((leans_of_norm (a := (S.N i)⁻¹ * w * 2 ^ n) (fun _ _ _ q t => ?_) (by positivity)).smul N0.le (le_of_eq (by field_simp)) (by linarith) (le_of_eq (by field_simp)))
  exact (FormsAsCovers.Near.isTest_of_dom q t (by positivity) (dom_scaled T (dom u mem))).of_le (by rw [price _ T.const]; apply le_of_eq; ring)

variable (cV : IsConvex (-V)) (cz : IsConvex z) (unit : ∀ υ ∈ L, υ ∈ units P)
include unit

theorem convex_ends : IsConvex (ends L) := list_sum_mem (S := (whole P).Convex) (List.forall_mem_map.2 fun υ m => (IsConvex.of_unit (unit υ m)).max .zero)

include cV cz

theorem concave (n) : -support z V L n ∈ (whole P).Convex := by
  rw [support, neg_inf, neg_sub', neg_sub', sub_neg_eq_add, sub_neg_eq_add]
  exact (whole P).sup_mem (add_mem cV (nsmul_mem (convex_ends unit) n)) (add_mem cV (nsmul_mem cz n))

theorem eventually_nearly : ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃S : Scale X⦄ ⦃w Φ⦄, G.1 ∈ Deg S.H → ends L ∈ S.base → IsLean z V w S L Φ →
    ∃ c ≥ 0, ∀ ⦃b⦄ (f : S.Fits b), (∀ υ ∈ L, f.family.Dom w υ⁺) → ∃ n, f.family.Nearly (.proj 0 ∘ₗ Φ ·) {support z V L n} c := by
  filter_upwards [eventually_stage (d := d) (eventually_countable_forall.2 fun n => (Tests.Space.eventually_nef (concave cV cz unit n)).and
    (Tests.Space.eventually_nef ((whole P).sup_mem (concave cV cz unit n) (zero_mem _))))] with G concavity X S w Φ mem base ⟨a, a0, h⟩
  have := (modelConstantsCost d).one_le
  refine ⟨(modelConstantsCost d).K * (a + 4), by positivity, fun b f dom => ?_⟩
  obtain ⟨g, g0, h⟩ := h f dom 1 one_pos
  obtain ⟨⟨x, -, (dom : f.family.Dom x _)⟩, k, big⟩ := And.intro (f.family.scaled base) (exists_nat_ge g)
  have k0 := g0.trans_le big
  refine h.exists.imp fun n h ε ε0 => ((dom.smul g0.le).cone (smul_nonneg g0.le (ends_nonneg L)) S.lim ((modelConstantsCost d).K * g)).imp fun Λ cone θ m => ?_
  filter_upwards [h, cone θ m, S.lim.eventually_ge_atTop (k * g * x)] with i h cone large Y E thick lies
  obtain ⟨T⟩ := nonempty_stage (Y := Y) (f.family.ample i) (Fibres.deg_le S.deg S.maj)
  have := size_nonneg (f.family.h i) E
  refine (h T).le fun ξ ⟨μ, near, _, all, slope⟩ => ?_
  have slopes : Exact.Slopes (support z V L n) (ends L) T.T (a + 1) g (T.T.op ξ T.χ) := slope.mono fun _ slope M on => by
    grw [← sub_add_cancel ξ μ, map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, near T.test (T.test.mono (by simp)) on, slope M T.test]; simp
  rw [← T.chi thick, ← T.const, derive_apply T.div]
  grw [slopes.abs_le (g := g * 1) T.fit.quiet (concavity T mem n) (ends_nonneg L) (dom_scaled T dom) ⟨thick_top.additive_op T.test.1 ξ, by positivity, fun m => all T.test m⟩ (by positivity)
    g0.le g0 (Nat.cast_pos.1 k0) (by rw [mul_left_comm]; exact inv_mul_le_one_of_le₀ large (S.pos i).le) (T.lies thick (lies _ rfl)), T.mass, ← cone T thick, ← ε0.le, ← big,
    ← show a + 3 ≤ a + 4 by linarith]
  apply le_of_eq; field_simp; ring

end Long

variable [Divisors P] {d m : ℕ} [NeZero d] {B : ℝ} {L : List (P → ℝ)}

def _root_.FormsAsCovers.Summit.Layers.Factor.IsLong (x : Factor d m z V B) : Prop := ∃ A, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ k > (0 : ℕ), ∃ (l : ℕ) (b : ℝ), ∀ C : P → ℝ, IsConvex (-C) →
  (∀ p, 0 < C p → C p ≤ V p - k * x.υ p ∧ C p ≤ V p - l * z p) → ∀ᶠ T in (whole P).rich, Exact.Fit (modelConstantsCost d) T → R • T.H - (x.H + x.Z) ∘ x.map 1 ∈ T.Nef →
    R • T.H - x.Z ∘ x.map (k : ℝ)⁻¹ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • x.Z ∘ x.map 1 ∈ T.Nef → ∀ t > 0, T.Dom t x.υ⁺ →
      ∀ᶠ j in atTop, Exact.Leans C x.υ⁺ T (A * R ^ (m + 1) * t) (b / N) (ε / N) (x.ζ.poly (point V x.υ) j)

theorem isLong_of {Q : Type} [Divisors Q] {ρ : P → Q} {pulls : Pulls ρ} {υ} {unit : υ ∈ units P} {ζ : Exact.Class Q} {z V H Z κ t b} {le : modelConstantsCost d ≤ κ} {convex dom}
    {exact : ζ.IsExact V H Z κ m b} {thin} {deep : ζ.IsDeep z V t H Z κ m} {first : b ∈ Set.Ioc 0 B} {second} (h : ζ.IsLean z V H Z κ m) :
    (Factor.of pulls unit le convex dom exact thin deep first second).IsLong := by
  refine (h.lower le).long.imp fun _ h R one ε p => (h R one ε p).imp fun _ => .imp_right <| .imp fun _ => .imp fun _ h => ?_
  replace h := h P _ (pulls.line unit)
  simp only [Exact.Class.line, ← Exact.Class.pull_poly, Exact.Class.pull_pull] at h
  rw [show (Factor.of pulls unit le convex dom exact thin deep first second).map 1 = fun p => (p, υ p) by ext <;> simp [Exact.thin, Factor.of]]
  exact h

open Long in
set_option maxHeartbeats 800000 in
theorem eventually_isLean {x : Factor d m z V B} (h : x.IsLong) (cV : IsConvex (-V)) (cz : IsConvex z) (z0 : 0 ≤ z) (unit : ∀ υ ∈ L, υ ∈ units P) (mem : x.υ ∈ L) :
    ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃S : Scale X⦄ ⦃w⦄, G.1 ∈ Deg S.H → x.H ∘ x.map 1 ∈ Deg S.H → (∀ n > (0 : ℕ), x.Z ∘ x.map (n : ℝ)⁻¹ ∈ Deg S.B) → 0 < w →
      IsLean z V w S L (x.op S.fits.family 1) := by
  obtain ⟨⟨A, h⟩, b₀, ⟨b0, -⟩, exact⟩ := And.intro h x.exact
  choose k k0 l b h using fun R e : ℕ => h (R + 1) (by simp) (1 / (e + 1)) (by positivity)
  have le : x.υ⁺ ≤ ends L := List.single_le_sum (List.forall_mem_map.2 fun _ _ => posPart_nonneg _) _ (List.mem_map_of_mem mem)
  filter_upwards [eventually_stage (d := d) ((exact P _ (x.pulls 1)).and ((Tests.Space.eventually_div (Fibres.unit_div x.unit)).and
      (Tests.Space.eventually_div (Tests.Space.mem_div (Y := whole P) (convex_ends unit))))),
    eventually_stage (d := d) (eventually_countable_forall.2 fun R => eventually_countable_forall.2 fun e => eventually_countable_forall.2 fun n =>
      eventually_imp_distrib_left.2 fun big : k R e ≤ n ∧ l R e ≤ n => h R e _ (concave cV cz unit n) fun p _ => by
        obtain ⟨a, b⟩ : 0 ≤ ends L p ∧ 0 ≤ z p := ⟨ends_nonneg L p, z0 p⟩
        simp only [Long.support, Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul (α := ℝ)]
        exact ⟨by grw [min_le_left, (le_posPart x.υ).trans le p, big.1], by grw [min_le_right, big.2]⟩)] with G exact h X S w mG mH thin w0
  have mZ : x.Z ∘ x.map 1 ∈ Deg S.B := by simpa using thin 1 one_pos
  have deg {H : (convex P).Convex} {u} (m : u ∈ Deg H) : ∀ᶠ R : ℝ in atTop, (convex P).Dominates (R • H.1) u :=
    ((IsAmple.polar (A := X.self.all.rich H)).eventually ⟨u, m⟩).mono fun _ k => ⟨k.1, k.2⟩
  obtain ⟨c, c0, ample⟩ := S.ample
  obtain ⟨R, one, both⟩ := (((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const c0).eventually
    ((deg mH).and (deg (add_mem mH (Fibres.deg_le S.mem mZ))))).exists
  refine ⟨(|A| + 1) * (R + 1) ^ (m + 1) * w, by positivity, fun _ f dom ε ε0 => ?_⟩
  have scaled {u} (m : u ∈ Deg S.B) : ∃ y > 0, f.family.Dom y u :=
    let ⟨⟨_, p, more⟩, _, q, k⟩ := And.intro f.2 ((eventually_gt_atTop 0).and (deg m)).exists; ⟨_, div_pos q p, f.dom p more q.le k⟩
  obtain ⟨y, y0, wall⟩ := scaled mZ
  obtain ⟨e, small⟩ := exists_nat_one_div_lt (div_pos ε0 y0)
  obtain ⟨y', -, thin⟩ := scaled (thin _ (k0 R e))
  refine ⟨y * (b₀ * (R + 1) ^ (m + 1) + 2 * (1 + 2 ^ (modelConstantsCost d).C) * |b R e|), by positivity, ((eventually_ge_atTop (k R e)).and (eventually_ge_atTop (l R e))).mono fun n big => ?_⟩
  filter_upwards [S.lim.eventually_ge_atTop y, S.lim.eventually_ge_atTop y'] with i l₁ l₂ Y T
  have N0 := S.pos i
  have fixed {u} (k : (convex P).Dominates (((R + 1) * c) • S.H.1) u) := (dom_of T (c := R + 1) (k.mono (by
    convert (convex P).Convex.smul_mem R.cast_add_one_pos.le (add_mem ample ((convex P).Convex.smul_mem N0.le f.convex)) using 1; module))).2
  have nef := (((dom_scaled T wall).smul (abs_of_pos (div_pos N0 y0)).le).mono (R' := 1) (le_of_eq (by dsimp only; field_simp))).2
  rw [one_smul] at nef
  obtain ⟨exact, a, b⟩ := exact T mG
  refine Limit.limit (θ := x.ζ.poly (point V ((1 : ℝ)⁻¹ • x.υ))) ?_
  filter_upwards [exact T.fit _ (by simp) (fixed one) _ ((one_le_div y0).2 l₁) nef, h T mG R e n big T.fit (fixed both)
    ((dom_scaled T thin).mono ((inv_mul_le_one_of_le₀ l₂ N0.le).trans (by simp))).2 _ ((one_le_div y0).2 l₁) nef _ (mul_pos (inv_pos.2 N0) w0) (dom_scaled T (dom _ mem))]
    with j (norm : NormOn _ _ ((x.ζ.pull id).poly (point V ((1 : ℝ)⁻¹ • x.υ)) j) _) h
  rw [Exact.Class.pull_id] at norm; rw [inv_one, one_smul] at norm ⊢
  refine (leans_of_le T.fit.rules ⟨a, posPart_nonneg _⟩ ⟨b, ends_nonneg L⟩ le norm (by positivity) h).smul (c := 1 * S.N i) (by positivity) ?_ ?_ ?_
  · grw [← (le_abs_self A).trans (lt_add_one _).le]; apply le_of_eq; field_simp
  · grw [small.le]; apply le_of_eq; field_simp
  rw [abs_div, abs_of_pos (div_pos N0 y0)]; apply le_of_eq; field_simp

theorem eventually_isLong {k : List (Factor d m z V B)} {l : List (P → ℝ)} (long : ∀ x ∈ k, x.IsLong) (unit : ∀ υ ∈ l, υ ∈ units P) (cV : IsConvex (-V)) (cz : IsConvex z) (z0 : 0 ≤ z) :
    ∀ᶠ H in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃S : Scale X⦄, H.1 ∈ Deg S.H → S.Holds k l → (∀ x ∈ k, ∀ n > (0 : ℕ), x.Z ∘ x.map (n : ℝ)⁻¹ ∈ Deg S.B) →
      z ∈ S.base → V ∈ S.base → S.IsLong k l := by
  have units : ∀ υ ∈ lines k l, υ ∈ units P := List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x _ => x.unit, unit⟩
  filter_upwards [Long.eventually_nearly (d := d) cV cz units,
    k.finite_toSet.eventually_all.2 fun x m => eventually_isLean (long x m) cV cz z0 units (List.mem_append_left _ (List.mem_map_of_mem m))] with H nearly each X S mem holds thin mz mV w w0
  have base : ends (lines k l) ∈ S.base := list_sum_mem (List.forall_mem_map.2 fun u m => S.posPart (holds.line u m))
  refine (nearly mem base ((Long.isLean_prod (l := l) fun _ m => Long.isLean_spare w0 (List.mem_append_right _ m)).mul
    (Long.isLean_prod fun x m => each x m mem (holds.factor x m).1 (thin x m) w0))).imp fun c => .imp_right fun h b f dom => ?_
  refine (h f fun υ m i => ((dom υ m).smul (abs_of_pos (S.pos i)).le).mono (by convert (convex P).Convex.smul_mem w0.le S.U.2 using 1; module)).imp fun n h =>
    (eventually_ge_atTop n).mono fun j le D small => Nearly.on h small (inf_mem (F := f.family) (sub_mem mV (nsmul_mem base n)) (sub_mem mV (nsmul_mem mz j))) ?_
  rintro _ rfl
  exact posPart_mono (inf_le_inf_left _ (sub_le_sub_left (nsmul_le_nsmul_left z0 le) V))

end FormsAsCovers.Summit.Boundary
