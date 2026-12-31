import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ExactTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GlobalNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.InvertibleLocus

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Filter
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Tests.Space (eventually_nef)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Exact (Class IsSlim IsLow Pulls modelConstantsCost thin)
open MvPolynomial (rename)
open Real (exp exp_pos)

variable {P Q : Type} [Divisors P] [Divisors Q] {n : ℕ} [Grand.HasField n] (d m : ℕ) [NeZero d] (pr : Q → Graph.Pair n) (z V : Q → ℝ) (graph : Q → ℂ) (B : ℝ)

structure Source where
  ζ : Class Q
  (H Z : Q × ℝ → ℝ)
  ξ : ℂ → ℕ → Tests.Poly (Q × ℝ)
  one_le : 1 ≤ B
  valid : ζ.IsValid m
  concave : IsConvex (-V)
  convex : IsConvex H ∧ IsConvex Z
  exact : ∃ b ≤ B, ζ.IsExact V H Z (modelConstantsCost d) m b
  lean : ∃ h : ζ.IsLean z V H Z (modelConstantsCost d) m, h.fat.choose ≤ B
  flat (l) : IsSlim (z ⊓ V) {x | 0 < Exact.inside z V l x} (ζ.line V) H Z (modelConstantsCost d) (m + 1) (B * exp (-l / 4)) 0
  graphs : ∀ β : ℂ, ‖β‖ ∈ Set.Icc 4⁻¹ 4 → ∀ w ≥ 0, ∀ l : ℕ, B * (w + exp (-l / 4)) ≤ 1 →
    letI Ω := {x : Q × ℝ | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1}; letI I := Ω ∩ {x | x.2 < 3 * z x.1}; letI θ := ζ.line V + ξ β
    IsSlim (z ⊓ V) Ω (ξ β) H Z (modelConstantsCost d) (m + 1) (B * (w + exp (-l / 4))) 0 ∧ IsSlim (z ⊓ V) I θ (H + Z) FormsAsCovers.Near.Line.pt (modelConstantsCost d) (m + 1) B 0 ∧
      Exact.IsSteady pr (z ⊓ V) I θ (H + Z) (modelConstantsCost d) (m + 1) ∧ ∀ ε > 0, ∀ᶠ i in atTop, IsSlim (z ⊓ V) I (θ · - θ i) (H + Z) 0 (modelConstantsCost d) (m + 1) 0 ε

variable {d m pr z V graph B}

theorem exists_source {ζ : Class Q} {H Z b t} (div : z ∈ (whole Q).Div) (valid : ζ.IsValid m) (concavity : IsConvex (-V)) (convex : IsConvex H ∧ IsConvex Z)
    (exact : ζ.IsExact V H Z (modelConstantsCost d) m b) (deep : ζ.IsDeep z V t H Z (modelConstantsCost d) m)
    (lean : ζ.IsLean z V H Z (modelConstantsCost d) m) (graphs : ζ.HasGraphs pr z V graph H Z (modelConstantsCost d) m) :
    ∀ᶠ B in atTop, ∃ s : Source d m pr z V graph B, s.ζ = ζ ∧ s.H = H ∧ s.Z = Z := by
  have low : IsLow z V (z ⊓ V) := ⟨Tests.Space.inf_div div (Exact.div_of_concave concavity), fun _ p => ⟨min_le_left .., (lt_min_iff.1 p).2⟩⟩
  obtain ⟨b₁, flat⟩ := deep.flat
  obtain ⟨b₂, -, graphs⟩ := graphs
  choose! ξ graphs using graphs
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop b, eventually_ge_atTop b₁, eventually_ge_atTop b₂, eventually_ge_atTop lean.fat.choose] with B one l₀ l₁ l₂ l₃
  refine ⟨⟨ζ, H, Z, ξ, one, valid, concavity, convex, ⟨b, l₀, exact⟩, ⟨lean, l₃⟩, fun l => (flat _ low l).of_le le_rfl (by gcongr) le_rfl, fun β i w w0 l small => ?_⟩, rfl, rfl, rfl⟩
  obtain ⟨first, -, second, rest⟩ := graphs β i _ low w w0 l (by grw [l₂, small])
  exact ⟨first.of_le le_rfl (by gcongr) le_rfl, second.of_le le_rfl l₂ le_rfl, rest⟩

theorem nef_trans {T : Sheaves P} {U H : P → ℝ} {R : ℝ} (p : 0 ≤ R) (a : T.H - U ∈ T.Nef) (b : R • U - H ∈ T.Nef) : R • T.H - H ∈ T.Nef := by
  convert add_mem (T.Nef.smul_mem p a) b using 1; module

namespace Source
variable (s : Source d m pr z V graph B) (b : Band P) (ρ : P → Q) (υ : P → ℝ) (R : ℝ)

structure Serves : Prop where
  pulls : Pulls ρ
  unit : υ ∈ units P
  z : b.z = z ∘ ρ
  V : b.V = V ∘ ρ
  graph : b.graph = graph ∘ ρ
  one_le : 1 ≤ R
  big : R ^ (m + 1) * B ≤ b.B
  polar : IsConvex (R • b.U - (s.H + s.Z) ∘ fun p => (ρ p, υ p))
  base : IsConvex (b.Z - s.Z ∘ fun p => (ρ p, υ p))
  long : IsConvex (b.Z - υ ⊔ 0)

namespace Serves
variable {s b ρ υ R} (h : s.Serves b ρ υ R)
local notation "𝛔" => fun p => (ρ p, υ p)
include h

theorem first : IsConvex (R • b.U - s.H ∘ 𝛔) := (h.polar.add (h.pulls.line h.unit s.convex.2)).congr fun _ => by dsimp; ring

theorem rename_hasLimitingNorm {Ω Ω' θ H Z Z' a e C} (k : IsSlim (z ⊓ V) Ω θ H Z (modelConstantsCost d) (m + 1) a e) (holds : b.Holds Ω' C) (sub : ∀ p ∈ Ω', b.z p ≤ b.V p ∧ (ρ p, υ p) ∈ Ω)
    (x : IsConvex (R • b.U - H ∘ 𝛔)) (y : IsConvex (Z' - Z ∘ 𝛔)) : HasLimitingNorm d b.U Z' {C} (fun j => rename (· ∘ 𝛔) (θ j)) (R ^ (m + 1) * a) (R ^ (m + 1) * e) := by
  filter_upwards [k P _ (h.pulls.line h.unit) C holds.1 fun p q => (sub p (holds.2 q).2).imp_left fun l =>
    le_min ((holds.2 q).1.trans (congrFun h.z p).le) (((holds.2 q).1.trans l).trans (congrFun h.V p).le), eventually_nef (Y := whole P) x, eventually_nef (Y := whole P) y]
    with T k x y fit u N one z ε ε0
  refine (k fit R h.one_le (nef_trans (zero_le_one.trans h.one_le) u x) N one (by convert add_mem z (T.Nef.smul_mem (zero_le_one.trans one) y) using 1; module) ε ε0).mono fun j k => ?_
  simpa only [Acts, Exact.NormNear, Set.mem_singleton_iff, forall_eq, mul_add, mul_div_assoc] using k

theorem graphs {β w l} (g : b.Good β w l) : type_of% (s.graphs β g.mem w g.nonneg l
    (le_trans (by have := g.nonneg; have := s.one_le; grw [← h.big, ← one_le_pow₀ h.one_le, one_mul]) g.small)) :=
  s.graphs β g.mem w g.nonneg l (le_trans (by have := g.nonneg; have := s.one_le; grw [← h.big, ← one_le_pow₀ h.one_le, one_mul]) g.small)

theorem sector {β w l p} (g : b.Good β w l) (i : p ∈ b.sector β w l) : b.z p ≤ b.V p ∧ ‖graph (ρ p) - β‖ ≤ w ∧ l * z (ρ p) < V (ρ p) :=
  ⟨(le_mul_of_one_le_left (b.z_eq p ▸ le_max_right ..) (mod_cast le_trans (by simp) g.deep)).trans i.2.le, by simpa [Band.sector, h.z, h.V, h.graph] using i⟩

def factorPolynomialData : LinePolynomialData d b where
  υ := υ
  θ j := rename (· ∘ 𝛔) (s.ζ.line V j)
  ξ β j := rename (· ∘ 𝛔) (s.ξ β j)
  unit := h.unit
  long := h.long
  exact := by
    obtain ⟨a, le, k⟩ := s.exact
    have R1 := h.one_le
    filter_upwards [k P _ (h.pulls.line h.unit), eventually_nef (Y := whole P) h.first, eventually_nef (Y := whole P) h.base] with T k x y fit u N one z ε ε0
    refine Eventually.mono (k fit R R1 (nef_trans (by positivity) u x) N one (by convert add_mem z (T.Nef.smul_mem (zero_le_one.trans one) y) using 1; module))
      fun j k c _ χ _ t => ?_
    replace t := t.mono (Q' := fun _ => True) fun _ _ _ => False.elim
    have := t.2; have := b.one_le
    refine ⟨(T.thick_top.additive_op t.1 _).mono fun _ _ => trivial, by positivity, fun {M} _ => ?_⟩
    rw [Class.line, ← Class.pull_poly, Class.pull_pull]
    refine (k t trivial).trans ?_
    have := T.mass_nonneg M
    grw [le, ← h.big, ← ε0.le, add_zero, add_zero, mul_comm B]
  flat l C one holds := (h.rename_hasLimitingNorm (s.flat l) holds (fun p i => ⟨by linarith [i.1, i.2.1, b.z_eq p ▸ le_max_right (b.a p) 0], by simpa [Exact.inside, h.z, h.V, and_assoc] using i⟩)
    h.first h.base).mono (by grw [← mul_assoc, h.big]) (by simp)
  small β w l C g holds := (h.rename_hasLimitingNorm (h.graphs g).1 holds (fun _ => h.sector g) h.first h.base).mono (by have := g.nonneg; grw [← mul_assoc, h.big]) (by simp)
  line β w l C g holds := by
    have sub p (i : p ∈ {p ∈ b.sector β w l | υ p < 3 * b.z p}) := (h.sector g i.1).imp_right (And.intro · (h.z ▸ i.2))
    have R1 := h.one_le
    refine ⟨by simpa [Pi.add_def] using (h.rename_hasLimitingNorm (Z' := υ ⊔ 0) (h.graphs g).2.1 holds sub h.polar (IsConvex.zero.congr fun _ => (sub_self _).symm)).mono h.big le_rfl, fun ε ε0 => ?_⟩
    obtain ⟨i, k⟩ := ((h.graphs g).2.2.2 (ε / R ^ (m + 1)) (by positivity)).exists
    exact ⟨rename (· ∘ 𝛔) ((s.ζ.line V + s.ξ β) i), by
      simpa using (h.rename_hasLimitingNorm (Z' := 0) k holds sub h.polar (IsConvex.zero.congr (by simp))).mono le_rfl (mul_div_cancel₀ ε (by positivity)).le⟩

theorem theta_eq_poly_point : h.factorPolynomialData.θ = (s.ζ.pull ρ).poly (Exact.point b.V υ) := funext fun j =>
  (Class.pull_poly ..).symm.trans (by rw [Class.pull_pull, h.V]; rfl)

theorem isFat {c R' : ℝ} (one : 1 ≤ c) (middle : IsConvex (R • b.U - fun p => s.H (ρ p, 0))) (le : R ≤ R') (wall : IsConvex (R' • b.U - (s.H + s.Z) ∘ thin c ∘ 𝛔)) :
    h.factorPolynomialData.IsFat c fun j => c • rename (· ∘ thin c ∘ 𝛔) (s.ζ.line V j) := by
  obtain ⟨lean, small⟩ := s.lean
  have c0 := one_pos.trans_le one; have R1 := h.one_le; have R1' := R1.trans le; have B1 := s.one_le
  have pulls : Pulls (thin c ∘ 𝛔) := h.pulls.line (Submodule.smul_mem _ c⁻¹ h.unit)
  have scale {T : Sheaves P} {θ χ M} : |T.op (c • θ) χ M| = c * |T.op θ χ M| := by simp [abs_of_pos c0]
  refine ⟨?_, fun ε ε0 => ?_, fun ε ε0 => ?_⟩
  · obtain ⟨a, -, k⟩ := s.exact
    refine ⟨c * (a * R' ^ (m + 1)), ?_⟩
    filter_upwards [k.light s.valid s.concave s.convex.1 s.convex.2 pulls, eventually_nef (Y := whole P) wall] with T k x fit u
    exact (k fit R' R1' (nef_trans (by positivity) u x)).mono fun j k _ _ t M _ => by grw [scale, k t trivial]; linarith
  · obtain ⟨r, r0, l₀, k⟩ := lean.fat.choose_spec R' R1' (ε / c) (by positivity)
    filter_upwards [eventually_ge_atTop l₀, tendsto_natCast_atTop_atTop.eventually_ge_atTop r⁻¹] with l deep large C under
    filter_upwards [k P _ pulls C under.1 fun p q => ⟨(inv_mul_lt_iff₀ c0).2 (((under.2 q).2 υ rfl).trans_eq (congrArg (c * · p) h.V)), (under.2 q).1.trans (by
        have := b.z_eq p ▸ le_max_right (b.a p) 0
        grw [← deep, h.V, h.z]; rfl)⟩, eventually_nef (Y := whole P) wall, eventually_nef (Y := whole P) middle, eventually_nef (Y := whole P) b.convex_z,
      eventually_nef (Y := whole P) b.convex.1, eventually_nef (Y := whole P) h.factorPolynomialData.convex] with T k x y z U pt fit u N N1 long
    have more : T.H - b.U ∈ T.Nef := by convert add_mem u (T.Nef.smul_mem l.cast_nonneg z) using 1; module
    have dom {u} {a : ℝ} (p : 0 ≤ a) (n : u ∈ T.Nef) (k : T.H - a • u ∈ T.Nef) : T.Dom 1 (a • u) := ⟨by simpa using add_mem T.nef (T.Nef.smul_mem p n), by simpa⟩
    have l0 := (inv_pos.2 r0).trans_le large
    refine (k fit (nef_trans (by positivity) more x) ?_ R R1 (nef_trans (by positivity) more y) ((c * N)⁻¹ * 1) (by positivity) ?_).mono fun j k _ _ _ M t t' on => ?_
    · have := ((dom l0.le z (by convert add_mem u U using 1; module)).smul (abs_of_pos (inv_pos.2 l0) |>.trans_le (inv_le_of_inv_le₀ r0 large)))
      rwa [inv_smul_smul₀ l0.ne', mul_one, h.z] at this
    · convert (dom (by positivity) pt long).smul (abs_of_pos (show 0 < (c * N)⁻¹ by positivity)).le using 1
      ext p; change max (c⁻¹ * υ p) 0 = _ * (N * max (υ p) 0)
      rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (by positivity), mul_max_of_nonneg _ _ (by positivity), mul_zero]
    have := t'.2; have := T.mass_nonneg M
    grw [scale, k t t' on, small, ← h.big, pow_le_pow_right₀ R1 m.le_succ]; exact le_of_eq (by field_simp)
  have back : thin c⁻¹ ∘ thin c ∘ 𝛔 = 𝛔 := funext fun p => Prod.ext rfl (inv_mul_cancel_left₀ (by positivity) _)
  filter_upwards [lean.thin c⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ one⟩ R' R1' (ε / c) (by positivity) P _ pulls, eventually_nef (Y := whole P) wall,
    eventually_nef (Y := whole P) h.polar] with T k x y fit u
  rw [back] at k
  refine (k fit (nef_trans (by positivity) u x) (by convert add_mem (nef_trans (zero_le_one.trans R1) u y) (T.Nef.smul_mem (sub_nonneg.2 le) T.nef) using 1; module)).mono
    fun j k _ _ t M on => ?_
  refine le_of_eq_of_le (Eq.trans ?_ scale) ((mul_le_mul_of_nonneg_left (k t ⟨(on _ (.inr rfl)).of_le c fun p _ => ?_, (on _ (.inl h.z.symm))⟩) c0.le).trans_eq (by field_simp))
  · rw [smul_sub, smul_inv_smul₀ c0.ne']; rfl
  change b.V p - max (υ p) 0 ≤ c * (c⁻¹ * V (ρ p) - max (c⁻¹ * υ p) 0)
  simp [mul_sub, mul_max_of_nonneg _ _ c0.le, c0.ne', h.V]

theorem converges : h.factorPolynomialData.Converges := by
  obtain ⟨A, k⟩ := s.lean.1.cauchy
  have R1 := h.one_le
  refine ⟨A * R ^ (m + 1), fun ε ε0 => ?_⟩
  obtain ⟨π, k⟩ := k (ε / R ^ (m + 1)) (by positivity)
  replace k := ((k P _ (h.pulls.line h.unit)).and (eventually_nef (Y := whole P) h.polar)).mono fun T k fit u => k.1 fit R R1 (nef_trans (zero_le_one.trans R1) u k.2)
  rw [div_mul_cancel₀ _ (by positivity)] at k
  exact ⟨rename (· ∘ 𝛔) π, k.mono fun T k fit u => .of_forall fun _ _ _ t _ _ => (k fit u).1 t trivial,
    k.mono fun T k fit u => (k fit u).2.mono fun j k _ _ t _ on => by have := k t (h.z ▸ on.2); rwa [map_sub] at this⟩

open NumberField in
theorem faint [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] {N η c ε} {A : Exact.TubeFamily N pr η} {f} (ext : s.ζ.Extends (fun p => (pr p).chain.z) (Exact.patch (A.patches f)))
    (family : Infinity.True.IsFamily pr) (ez : z = fun p => (pr p).chain.z) (le : (2 : ℝ) • V ≤ A.W) (one : (1 : ℝ) ≤ c) (ε0 : 0 < ε) :
    Faint d b ((fun j => c • rename (· ∘ thin c ∘ 𝛔) (s.ζ.line V j)) - h.factorPolynomialData.θ) ε (b.V - υ ⊔ 0) := by
  have c0 := one_pos.trans_le one; have dV := Exact.div_of_concave b.concave
  filter_upwards [ext.linear (κ := modelConstantsCost d) (δ := c⁻¹) s.valid family h.pulls ⟨by positivity, inv_le_one_of_one_le₀ one⟩ (Exact.point_div dV (Submodule.smul_mem _ c⁻¹ h.unit))
    (Exact.point_div dV h.unit) (sub_mem dV (Fibres.unit_div h.unit)) le_sup_right le_sup_right fun p q => by
      have wide : 2 * b.V p ≤ A.W (ρ p) := h.V ▸ le _
      have x : 0 ≤ υ p → c⁻¹ * υ p ∈ Set.Icc 0 (υ p) := fun l => ⟨by positivity, mul_le_of_le_one_left l (inv_le_one_of_one_le₀ one)⟩
      have y : υ p ≤ 0 → c⁻¹ * υ p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      dsimp [Exact.point] at q ⊢; generalize c⁻¹ = a at x y; clear * - q wide x y; grind] with T k fit _
  refine .of_forall fun j _ _ t M on => ?_
  have e : rename (· ∘ thin c ∘ 𝛔) (s.ζ.line V j) = (s.ζ.pull ρ).poly (Exact.point b.V (c⁻¹ • υ)) j := (Class.pull_poly ..).symm.trans (by rw [Class.pull_pull, h.V]; rfl)
  have := t.2; have := T.mass_nonneg M
  simp [e, h.theta_eq_poly_point, k j fit t on.1 (by have := on.2; rwa [h.z, ez] at this), c0.ne']; positivity

theorem rename_line_eq_theta : (fun j => (1 : ℝ) • rename (· ∘ thin 1 ∘ 𝛔) (s.ζ.line V j)) = h.factorPolynomialData.θ := by simp [factorPolynomialData, Function.comp_def, thin]

end Serves

theorem eventually_walls {ρ : P → Q} {υ} (pulls : Pulls ρ) (unit : υ ∈ units P) :
    ∀ᶠ U in Fibres.polars P, ∀ c : ℕ, ∀ᶠ R : ℝ in atTop, IsConvex (R • U.1 - (s.H + s.Z) ∘ thin c ∘ fun p => (ρ p, υ p)) :=
  eventually_countable_forall.2 fun k => (Fibres.polars_mem (Tests.Space.mem_div (Y := whole P) (pulls.line (Submodule.smul_mem _ (k : ℝ)⁻¹ unit) (s.convex.1.add s.convex.2)))).mono fun U ⟨R, _, h⟩ =>
    (eventually_ge_atTop R).mono fun _ l => (IsConvex.add h (IsConvex.const_mul U.2 (sub_nonneg.2 l))).congr fun _ => by dsimp [thin]; ring

end Source

theorem exists_common_band {J : Type} [Fintype J] (s : J → Source d m pr z V graph B) {ρ : J → P → Q} {υ : J → P → ℝ} (b : Band P) (big : B ≤ b.B)
    (each : ∀ j, Pulls (ρ j) ∧ υ j ∈ units P ∧ b.z = z ∘ ρ j ∧ b.V = V ∘ ρ j ∧ b.graph = graph ∘ ρ j) :
    letI Z := b.Z + ∑ j, fun p => (s j).Z (ρ j p, υ j p) + max (υ j p) 0
    letI U := b.U + Z + ∑ j, fun p => (s j).H (ρ j p, υ j p) + (s j).H (ρ j p, 0)
    ∃ convex, IsConvex (Z - b.Z) ∧ IsConvex (U - b.U - Z) ∧
      ∀ j, (s j).Serves { b with U := U, Z := Z, convex } (ρ j) (υ j) 1 ∧ IsConvex ((1 : ℝ) • U - fun p => (s j).H (ρ j p, 0)) := by
  classical
  choose pulls unit ez eV eg using each
  choose cH cZ using (s · |>.convex)
  have sum {f : J → P → ℝ} (c : ∀ j, IsConvex (f j)) : IsConvex (∑ j, f j) ∧ ∀ i, IsConvex (∑ j, f j - f i) :=
    ⟨(whole P).Convex.sum_mem fun j _ => c j, fun i => Finset.sum_erase_eq_sub (f := f) (Finset.mem_univ i) ▸ (whole P).Convex.sum_mem fun j _ => c j⟩
  have pt j := (IsConvex.of_unit (unit j)).max .zero
  have h j := (pulls j).line (unit j) (cH j); have h₀ j := (pulls j).line (zero_mem _) (cH j); have k j := (pulls j).line (unit j) (cZ j)
  have x := sum (f := fun j p => (s j).Z (ρ j p, υ j p) + max (υ j p) 0) fun j => (k j).add (pt j)
  have y := sum (f := fun j p => (s j).H (ρ j p, υ j p) + (s j).H (ρ j p, 0)) fun j => (h j).add (h₀ j)
  exact ⟨⟨(b.convex.1.add (b.convex.2.add x.1)).add y.1, b.convex.2.add x.1⟩, by simpa using x.1, y.1.congr fun _ => by dsimp; ring, fun j =>
    ⟨⟨pulls j, unit j, ez j, eV j, eg j, le_rfl, by simpa, ((((b.convex.1.add b.convex.2).add (x.2 j)).add (y.2 j)).add ((pt j).add (h₀ j))).congr fun _ => by dsimp; ring,
      ((b.convex.2.add (x.2 j)).add (pt j)).congr fun _ => by dsimp; ring, ((b.convex.2.add (x.2 j)).add (k j)).congr fun _ => by dsimp; ring⟩,
      (((b.convex.1.add (b.convex.2.add x.1)).add (y.2 j)).add (h j)).congr fun _ => by dsimp; ring⟩⟩

variable (d) in
def pointNorm : ℝ := 2 ^ (Sheaves.price_exists_degreeNormBound_eq_pow (modelConstantsCost d).C).choose

variable {b : Band P} {υ U Z : P → ℝ} {s : Set (P → ℝ)} {a : ℝ}

theorem thick_all (T : Sheaves P) : T.IsThick fun M => ∀ C ∈ s, T.LiesOn C M := ⟨fun z C _ => (Sheaves.thick_liesOn C).1 z, fun u h C m => (Sheaves.thick_liesOn C).2 u (h C m),
  fun e x y C m => (Sheaves.thick_liesOn C).3 e (x C m) (y C m), fun e x y C m => (Sheaves.thick_liesOn C).4 e (x C m) (y C m)⟩

theorem slim_of_eventually_mem_thick {θ : ℕ → Tests.Poly P} {e} (a0 : 0 ≤ a) (e0 : 0 ≤ e) (null : ∀ᶠ T in (whole P).rich, ∀ j, θ j ∈ (thick_all (s := s) T).null) : HasLimitingNorm d U Z s θ a e :=
  null.mono fun T null _ _ _ _ _ _ _ => .of_forall fun j _ _ _ _ t => have := t.2
    ⟨(thick_all T).additive_op t.1 _, by positivity, fun {M} on => by have := T.mass_nonneg M; rw [(thick_all T).mem_null.1 (null j) t on, abs_zero]; positivity⟩

variable (unit : υ ∈ units P) (big : pointNorm d ≤ b.B)
include unit big

theorem eventually_point : ∀ᶠ T in (whole P).rich, Exact.Fit (modelConstantsCost d) T → ∀ N ≥ (1 : ℝ), T.H - N • (υ ⊔ 0) ∈ T.Nef →
    ∀ ⦃S c χ⦄, T.IsThick S → T.IsTest S c χ → T.IsTest S (b.B / N * c) (T.op (.X (υ ⊔ 0)) χ) := by
  filter_upwards [eventually_nef (Y := whole P) (u := υ ⊔ 0) ((IsConvex.of_unit unit).max .zero)] with T nef fit N one long S c χ thick t
  have := thick.isTest_smul (u := N • (υ ⊔ 0)) t le_rfl ⟨by simpa using add_mem T.nef (T.Nef.smul_mem (zero_le_one.trans one) nef), by simpa⟩ N⁻¹
  rw [inv_smul_smul₀ (by positivity), (Sheaves.price_exists_degreeNormBound_eq_pow (modelConstantsCost d).C).choose_spec T fit.rules.1, mul_one, ← pointNorm, abs_of_pos (by positivity)] at this
  exact this.of_le (by have := t.2; grw [big]; exact le_of_eq (by ring))

theorem slim_X_of_isConvex (long : IsConvex (Z - υ ⊔ 0)) : HasLimitingNorm d U Z s (fun _ => .X (υ ⊔ 0)) b.B 0 := by
  filter_upwards [eventually_point unit big, eventually_nef (Y := whole P) long] with T h long fit _ N one z ε ε0
  exact .of_forall fun _ _ _ _ _ t => (h fit N one (by convert add_mem z (T.Nef.smul_mem (zero_le_one.trans one) long) using 1; module) (thick_all T) t).of_le
    (by linarith [mul_nonneg ε0.le t.2])

def spare (long : IsConvex (b.Z - υ ⊔ 0)) : LinePolynomialData d b where
  υ := υ
  θ _ := .X (υ ⊔ 0)
  ξ := 0
  unit := unit
  long := long
  exact := slim_X_of_isConvex unit big long
  flat l C _ holds := slim_of_eventually_mem_thick (by have := b.one_le; positivity) le_rfl <| by
    filter_upwards [eventually_nef (Y := whole P) (IsConvex.of_unit unit), eventually_nef (Y := whole P) (IsConvex.of_unit (neg_mem unit)),
      Tests.Space.eventually_div (Fibres.unit_div unit), eventually_countable_forall.2 fun n : ℕ => Tests.Space.eventually_twist (Exact.div_of_concave holds.1)
        (nsmul_mem (neg_mem (Fibres.unit_div unit)) n) (nsmul_mem (neg_mem (Tests.Space.mem_div (Y := whole P) (IsConvex.of_unit unit))) n) fun p q =>
          congrArg (n • -·) (max_eq_left ((q.trans_le (holds.2 q).1).trans (holds.2 q).2.1).le)] with T up down div same _
    refine (thick_all T).X_mem div fun M on => ⟨_, fun n => (congrArg T.mass (same n M (on C rfl))).trans_le (Tests.Objects.Dom.mass_le ?_ le_rfl M)⟩
    exact ⟨by simpa using add_mem T.nef (nsmul_mem down n), by simpa using add_mem T.nef (nsmul_mem up n)⟩
  small β w l C g _ := slim_of_eventually_mem_thick (by have := b.one_le; have := g.nonneg; positivity) le_rfl (.of_forall fun _ _ => zero_mem _)
  line β w l C _ _ := ⟨by simpa using slim_X_of_isConvex unit big (Z := υ ⊔ 0) (IsConvex.zero.congr (by simp)),
    fun ε p => ⟨.X (υ ⊔ 0), slim_of_eventually_mem_thick le_rfl p.le (.of_forall fun _ _ => by simp)⟩⟩

theorem isFat_spare (long : IsConvex (b.Z - υ ⊔ 0)) (low : IsConvex (b.U - b.Z)) (c) : (spare unit big long).IsFat c fun _ => .X (υ ⊔ 0) := by
  refine ⟨⟨b.B / 1, ?_⟩, fun ε ε0 => .of_forall fun l C _ => (eventually_point unit big).mono fun T h fit _ N one long => .of_forall fun _ _ _ _ M s t on => ?_,
    fun ε ε0 => .of_forall fun T _ _ => .of_forall fun _ _ _ t M _ => ?_⟩
  · filter_upwards [eventually_point unit big, eventually_nef (Y := whole P) long, eventually_nef (Y := whole P) low] with T h x y fit u
    exact .of_forall fun _ _ _ t _ _ => (h fit 1 le_rfl (by simpa using add_mem (add_mem u y) x) T.thick_top t).le trivial
  · linarith [(h fit N one long (Sheaves.thick_liesOn C) t).le on, mul_nonneg (mul_nonneg ε0.le s.2) (T.mass_nonneg M)]
  have := t.2; have := T.mass_nonneg M
  simp [spare]; positivity

theorem converges_spare (long : IsConvex (b.Z - υ ⊔ 0)) (low : IsConvex (b.U - b.Z)) : (spare unit big long).Converges :=
  (isFat_spare unit big long low 1).global.imp fun _ h _ p => ⟨_, h, by simpa [spare, Pi.zero_def] using faint_zero p.le⟩

omit unit big in
theorem exact_eq {X : Summit.Model P d} (F : Layers.Family X) {z V B} {k : List (Layers.Factor d m z V B)} {l : List (P → ℝ)} {L : List (LinePolynomialData d b)}
    (e : L.map (·.θ) = l.map (fun υ _ => .X (υ ⊔ 0)) ++ k.map fun x => x.ζ.poly (Exact.point V x.υ)) : F.exact k l 1 = fun i => F.N i ^ L.length • global L (F.H i) := by
  have len : L.length = l.length + k.length := by simpa using congrArg List.length e
  ext1 i
  have := congr((List.map (Layers.limit (F.H i) (Cox.const d 0)) $e).prod)
  simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, limit_const] at this
  simp only [Layers.Family.exact, Layers.Factor.op, one_mul, inv_one, one_smul, prod_smul, smul_mul_smul_comm, global, product, this, len, pow_add, LinearMap.comp_smul]; rfl

end FormsAsCovers.Summit.Far.Scales
