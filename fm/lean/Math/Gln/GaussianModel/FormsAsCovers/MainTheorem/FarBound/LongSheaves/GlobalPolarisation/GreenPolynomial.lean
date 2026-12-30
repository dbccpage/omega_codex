import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.PolarisationExcess
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.UniformPolynomialNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.DivisorBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open RamanujanBound RamanujanBound.Axes Filter Transport Scales
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Tests.Space (eventually_nef)
open FormsAsCovers.Near (NormOn)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Exact (Pulls modelConstantsCost Fit)
open MvPolynomial (rename)
open Real (exp)

variable {P Q : Type} [Divisors P] [Divisors Q] {n d m : ℕ} [Grand.HasField n] [NeZero d] {pr : Q → Graph.Pair n} {z V : Q → ℝ} {graph : Q → ℂ} {B N R : ℝ}

structure Green (s : Scales.Source d m pr z V graph B) where
  Z₀ : Q × ℝ → ℝ
  μ : ℕ → Tests.Poly (Q × ℝ)
  e : ℕ
  norm : ℝ
  pos : 0 < e
  base : Exact.IsPureBase z V Z₀
  tied : Exact.Theta.IsTied (pr ∘ Prod.fst) Prod.snd Z₀
  mem (j) : μ j ∈ MvPolynomial.supported ℝ (whole (Q × ℝ)).Div
  lean (l : ℕ) {Y : Type} [Divisors Y] {σ : Y → Q × ℝ} {C : Y → ℝ} : Pulls σ → IsConvex (-C) → (∀ y, 0 < C y → (σ y).2 + z (σ y).1 < V (σ y).1 ∧ C y ≤ V (σ y).1 - l * z (σ y).1) →
    ∀ᶠ T in (whole Y).rich, Fit (modelConstantsCost d) T → ∀ R ≥ (1 : ℝ), ∀ n ≥ (1 : ℝ), R • T.H - (s.H + s.Z + n • Z₀) ∘ σ ∈ T.Nef → ∀ R₀ ≥ (1 : ℝ), R₀ • T.H - (fun y => s.H ((σ y).1, 0)) ∈ T.Nef →
      ∀ t > 0, T.Dom t (FormsAsCovers.Near.Line.pt ∘ σ) → ∀ ε > 0, ∀ᶠ j in atTop, Exact.NormLocal T C (rename (· ∘ σ) (s.ζ.line V j - μ j)) (norm * (R₀ ^ m * t + R ^ e * exp (-l / 4) / n)) ε
  small : ∃ A ≥ 0, ∀ ⦃Y : Type⦄ [Divisors Y] ⦃σ : Y → Q × ℝ⦄, Pulls σ → ∀ᶠ T in (whole Y).rich, Fit (modelConstantsCost d) T → ∀ R ≥ (1 : ℝ), R • T.H - (s.H + s.Z) ∘ σ ∈ T.Nef →
    ∀ r > 0, T.Dom r (fun y => z (σ y).1) → ∀ᶠ j in atTop, NormOn T (fun _ => True) (rename (· ∘ σ) (μ j)) (A * R ^ e * r)
  zero {Y : Type} [Divisors Y] {σ : Y → Q × ℝ} : Pulls σ → ∀ᶠ T in (whole Y).rich, Fit (modelConstantsCost d) T → ∀ j ⦃c χ M⦄, T.IsTest (fun _ => True) c χ →
    (T.mass (T.cone (fun y => z (σ y).1) M) = 0 → T.op (rename (· ∘ σ) (μ j)) χ M = 0) ∧ (T.LiesOn (fun y => -(σ y).2) M → T.op (rename (· ∘ σ) (s.ζ.line V j - μ j)) χ M = 0)

variable {s : Scales.Source d m pr z V graph B} {b : Band P} {ρ : P → Q} {υ F : P → ℝ} {U : (convex P).Convex}

theorem isPure_spare (unit : υ ∈ units P) (big : pointNorm d ≤ b.B) (long : IsConvex (b.Z - υ ⊔ 0)) (e) : IsPure e N U F (spare unit big long) fun _ => .X (υ ⊔ 0) := by
  have := b.one_le
  refine ⟨?_, ?_, fun _ _ => (eventually_point unit big).mono fun T h fit _ R _ _ K one long ε ε0 => .of_forall fun _ _ _ _ M s t on => ?_⟩
  · filter_upwards [eventually_countable_forall.2 fun n : ℕ => eventually_point (Submodule.smul_mem _ (n : ℝ)⁻¹ unit) big, Tests.Space.eventually_div (Fibres.unit_div unit)] with T h div fit
    obtain ⟨R, -, dom⟩ := Sheaves.exists_dom div
    obtain ⟨n, n0, le⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop R)).exists
    have e : ((n : ℝ)⁻¹ • υ) ⊔ 0 = (n : ℝ)⁻¹ • (υ ⊔ 0) := funext fun _ => by simp [mul_max_of_nonneg]
    refine ⟨n * b.B, by positivity, .of_forall fun _ c χ t M _ => ?_⟩
    have := (h n fit 1 le_rfl (by convert T.Nef.smul_mem (inv_nonneg.2 n.cast_nonneg) (dom.mono le).2 using 1; rw [e]; match_scalars <;> field_simp) T.thick_top t).le (M := M) trivial
    rw [e, T.thick_top.op_X_smul t trivial div, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at this
    linarith
  · filter_upwards [Tests.Space.eventually_div (Fibres.unit_div unit), eventually_countable_forall.2 fun n : ℕ =>
      Tests.Space.eventually_twist (Tests.Space.mem_div (Y := whole P) (IsConvex.of_unit (neg_mem unit))) (nsmul_mem (neg_mem (Fibres.unit_div unit)) n) (zero_mem _)
        fun p l => by simp [(neg_pos.1 l).le]] with T div same _ ε ε0
    refine .of_forall fun _ c χ t M on => ?_
    have := t.2; have := T.mass_nonneg M
    rw [show T.op (.X (υ ⊔ 0)) χ M = 0 from (Sheaves.thick_liesOn (-υ)).X_mem div (fun M on => ⟨_, fun n => (congrArg T.mass (same n M on)).le⟩) (t.mono fun _ _ => trivial) on, abs_zero]; positivity
  have := t.2; have := s.2; have := T.mass_nonneg M
  grw [(h fit K one long (Sheaves.thick_liesOn _) t).le on, ← ε0.le, ← le_add_of_nonneg_right (a := K⁻¹) (by positivity)]; apply le_of_eq; ring

namespace Green

def of (p : s.ζ.Purity z V s.H s.Z (modelConstantsCost d) m) (tied : Exact.Theta.IsTied (pr ∘ Prod.fst) Prod.snd p.Z₀) : Green s where
  Z₀ := p.Z₀
  μ j := .X (z ∘ Prod.fst) * p.ν j
  e := m + 1
  norm := p.lean.choose
  pos := m.succ_pos
  base := p.base
  tied := tied
  mem j := mul_mem (MvPolynomial.X_mem_supported.2 p.fibre.1) (p.valid j).2
  lean l Y _ σ C pulls concavity on := p.lean.choose_spec.2 l Y σ pulls C concavity on
  small := p.small.imp fun A ⟨pA, k⟩ => ⟨pA, fun _ _ _ pulls => (k pulls).mono fun T k fit R one nef r pr dom => .of_forall fun j _ _ t M _ => by
    have := t.2; have := T.mass_nonneg M; grw [k fit R one nef r pr dom j t trivial, pow_le_pow_right₀ one m.le_succ]⟩
  zero {Y} _ σ pulls := by
    filter_upwards [Tests.Space.eventually_div (pulls.div p.fibre.1), eventually_countable_forall.2 fun j =>
      Tests.Space.eventually_null (sub_mem (s.valid.pole s.concave pulls j) (Ideal.mul_mem_left _ (rename (· ∘ σ) (.X (z ∘ Prod.fst))) (p.pole Y σ pulls j)))
        (pulls.div (Tests.Space.mem_div (Y := whole _) (IsConvex.of_unit (neg_mem Infinity.True.unit_snd))))]
      with T div null fit j c χ M t
    exact ⟨fun h => by rw [map_mul (rename _), MvPolynomial.rename_X]; exact Exact.fibre_away fit ⟨div, fun _ => p.fibre.2 _⟩ t h _,
      fun on => by simpa only [← map_mul, ← map_sub] using null j (t.mono (by simp)) on⟩

variable (g : Green s)

variable (ρ υ N) in
def θ (j : ℕ) : Tests.Poly P := N • rename (· ∘ Exact.thin N ∘ fun p => (ρ p, υ p)) (s.ζ.line V j - g.μ j)

variable (ρ υ N) in
def round : P → ℝ := (s.H + s.Z + N • g.Z₀) ∘ Exact.thin N ∘ fun p => (ρ p, υ p)

variable (h : s.Serves b ρ υ R) (one : 1 ≤ N)
include h one

theorem isPure (big : g.norm ≤ b.B) (middle : IsConvex ((1 : ℝ) • U.1 - fun p => s.H (ρ p, 0))) (wall : IsConvex (F - g.round N ρ υ)) : IsPure g.e N U F h.factorPolynomialData (g.θ N ρ υ) := by
  have N0 := one_pos.trans_le one; have R1 := h.one_le; have B1 := s.one_le; have e0 := g.pos
  have pulls : Pulls (Exact.thin N ∘ fun p => (ρ p, υ p)) := h.pulls.line (Submodule.smul_mem _ N⁻¹ h.unit)
  have scale {T : Sheaves P} {θ χ M} : |T.op (N • θ) χ M| = N * |T.op θ χ M| := by simp [abs_of_pos N0]
  refine ⟨?_, (g.zero pulls).mono fun T k fit ε ε0 => .of_forall fun j _ _ t M on => ?_, fun {l C} two under => ?_⟩
  · obtain ⟨⟨a, -, k⟩, A, -, small⟩ := And.intro s.exact g.small
    filter_upwards [k.light s.valid s.concave s.convex.1 s.convex.2 pulls, small pulls, Tests.Space.eventually_div (Tests.Space.mem_div (Y := whole P) (pulls (s.convex.1.add s.convex.2))),
      Tests.Space.eventually_div (Tests.Space.mem_div (Y := whole P) (h.z ▸ b.convex_z))] with T k small x y fit
    obtain ⟨⟨S, -, x⟩, r, -, y⟩ := And.intro (Sheaves.exists_dom x) (Sheaves.exists_dom y)
    replace x := (x.mono (le_max_left S 1)).2
    refine ⟨N * max (a * max S 1 ^ (m + 1) + A * max S 1 ^ g.e * max r 1) 1, by positivity, ?_⟩
    filter_upwards [k fit _ le_sup_right x, small fit _ le_sup_right x _ (by positivity) (y.mono (le_max_left r 1))] with j k small c χ t M _
    have := t.2; have := T.mass_nonneg M
    grw [θ, scale, map_sub, map_sub, LinearMap.sub_apply, Pi.sub_apply, abs_sub, k t trivial, small t trivial, ← le_max_left (_ + _) 1]; linarith
  · have := t.2; have := T.mass_nonneg M
    rw [θ, scale, (k fit j t).2 (on.of_le N fun p _ => by simp [Exact.thin, N0.ne', Scales.Source.Serves.factorPolynomialData]), abs_zero, mul_zero]; positivity
  filter_upwards [g.lean l pulls under.1 fun p q => by
    obtain ⟨x, y⟩ := under.2 q
    have z0 := (le_sup_right.trans b.eq.le) p; specialize y υ rfl
    simp only [h.V, h.z] at x y z0
    exact ⟨show N⁻¹ * υ p + z (ρ p) < V (ρ p) by
      have a := (inv_mul_lt_iff₀ N0).2 (y.trans_eq (show _ = N * (V (ρ p) / 2) by dsimp; ring)); have b := mul_le_mul_of_nonneg_right (Nat.cast_le.2 two) z0
      dsimp at x b; push_cast at b; linarith, x⟩, eventually_nef (Y := whole P) wall, eventually_nef (Y := whole P) middle, eventually_nef (Y := whole P) h.factorPolynomialData.convex]
    with T k x y pt fit u S S1 round K K1 long ε ε0
  refine (k fit S S1 N one (by convert add_mem round x using 1; exact (sub_add_sub_cancel ..).symm) 1 le_rfl (nef_trans (by positivity) u y) ((N * K)⁻¹ * 1) (by positivity) ?_
    (ε / N) (by positivity)).mono fun j k _ _ _ M t t' on => ?_
  · have dom : T.Dom 1 (K • (υ ⊔ 0)) := ⟨by simpa using! add_mem T.nef (T.Nef.smul_mem (zero_le_one.trans K1) pt), by simpa using! long⟩
    convert dom.smul (abs_of_pos (show 0 < (N * K)⁻¹ by positivity)).le using 1
    ext p; change max (N⁻¹ * υ p) 0 = _ * (K * max (υ p) 0)
    rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (by positivity), mul_max_of_nonneg _ _ (by positivity), mul_zero]
  have := t'.2; have := T.mass_nonneg M
  rw [mul_pow, ← Real.exp_nat_mul, show g.e * (-l / (4 * g.e) : ℝ) = -l / 4 by field_simp]
  grw [θ, scale, k t t' on, big, one_pow]
  exact le_of_eq (by field_simp)

theorem exists_near (cU : IsConvex F) (wall : IsConvex (R • F - (s.H + s.Z) ∘ Exact.thin N ∘ fun p => (ρ p, υ p))) {r : ℝ} (r0 : 0 < r) :
    Broad d (F + r⁻¹ • b.z) ∅ ((fun j => N • rename (· ∘ Exact.thin N ∘ fun p => (ρ p, υ p)) (s.ζ.line V j)) - g.θ N ρ υ) (N * (g.small.choose * R ^ g.e * r)) := by
  have N0 := one_pos.trans_le one; have R1 := h.one_le
  filter_upwards [g.small.choose_spec.2 (σ := Exact.thin N ∘ fun p => (ρ p, υ p)) (h.pulls.line (Submodule.smul_mem _ N⁻¹ h.unit)), eventually_nef (Y := whole P) wall,
    eventually_nef (Y := whole P) cU, eventually_nef (Y := whole P) b.convex_z] with T k x y z fit u
  have dom : T.Dom r b.z := ⟨add_mem (T.Nef.smul_mem r0.le T.nef) z, by convert T.Nef.smul_mem r0.le (add_mem u y) using 1; match_scalars <;> field_simp; ring⟩
  refine (k fit R R1 (nef_trans (by positivity) (by convert add_mem u (T.Nef.smul_mem (inv_pos.2 r0).le z) using 1; module) x) r r0 (by rwa [h.z] at dom)).mono fun j k _ _ t M _ => ?_
  rw [Pi.sub_apply, θ, ← smul_sub, ← map_sub, sub_sub_cancel, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos N0]
  grw [k t trivial]; linarith

omit one in
theorem faint (C) : Faint d b ((fun j => N • rename (· ∘ Exact.thin N ∘ fun p => (ρ p, υ p)) (s.ζ.line V j)) - g.θ N ρ υ) 0 C :=
  (g.zero (σ := Exact.thin N ∘ fun p => (ρ p, υ p)) (h.pulls.line (Submodule.smul_mem _ N⁻¹ h.unit))).mono fun T k fit _ => .of_forall fun j _ _ t M on => by
    rw [Pi.sub_apply, θ, ← smul_sub, ← map_sub, sub_sub_cancel, map_smul, LinearMap.smul_apply, Pi.smul_apply, (k fit j t).1 (by rw [h.z] at on; exact on.2)]; simp

end Green

theorem always_change {ι : Type} {k : List ι} {f g : ι → ℕ → Tests.Poly P} {A a : ℝ} (cU : IsConvex F) (one : 1 ≤ A)
    (h : ∀ x ∈ k, Broad d F ∅ (f x) A ∧ Broad d F ∅ (g x) A ∧ Broad d F ∅ (f x - g x) a) :
    ∀ᶠ H in Fibres.polars P, Always d H F ∅ fun _ χ m => |product d H k f χ - product d H k g χ| ≤ A ^ k.length * k.length * a * m := by
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun x m => Eventually.and (h x m).1 (Eventually.and (h x m).2.1 (h x m).2.2))]
    with H all _ _ Γ R _ _ _ h E am u thick _
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, -, mass, chi⟩ := S.exists_out thick
  have nef := S.above cU u
  have near (x) (m : x ∈ k) : Layers.Within (Layers.limit H (Cox.const d 0) (f x) - Layers.limit H (Cox.const d 0) (g x)) M (a * S.T.mass M) := by
    rw [← limit_sub, ← S.const]
    exact within_limit S.div (((all x m).2.2 S.fit nef).mono fun j h c χ t => (h t fun _ => False.elim).trans_eq (by ring))
  have := Layers.Mild.change (f := fun x => Layers.limit H (Cox.const d 0) (f x)) (g := fun x => Layers.limit H (Cox.const d 0) (g x)) S.div one
    (fun x m => S.broad ((all x m).1 S.fit nef) (by positivity)) (fun x m => S.broad ((all x m).2.1 S.fit nef) (by positivity)) near one_pos (S.test fun _ => True)
  rw [S.chi, mass, chi] at this
  exact this.trans_eq (by simp [mul_assoc])

end FormsAsCovers.Summit.Far.Long
