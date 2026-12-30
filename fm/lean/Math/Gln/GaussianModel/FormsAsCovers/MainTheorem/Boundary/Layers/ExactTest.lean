import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ProductNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.DeepBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Grand.Limit (Divisors IsConvex majorant units)
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Near.Copy (whole)
open Fibres (derive polars hilbertTest points lifts)
open FormsAsCovers.Summit.Near (hilbertOf lifted)
open FormsAsCovers.Summit.Exact (point modelConstantsCost Pulls)

variable {P : Type} [Divisors P] {d m : ℕ} [NeZero d] {X : Summit.Model P d} {z V U υ u : P → ℝ} {B R δ p a : ℝ}

variable (d m z V B) in
structure Factor where
  ζ : Exact.Class P
  υ : P → ℝ
  unit : υ ∈ units P
  (H Z : P × ℝ → ℝ)
  convex : IsConvex H ∧ IsConvex Z
  dominates : (whole _).Dominates Z (point (V ∘ Prod.fst) Prod.snd)
  exact : ∃ b ∈ Ioc 0 B, ζ.IsExact V H Z (modelConstantsCost d) m b
  thin : ζ.IsThin V H Z (modelConstantsCost d)
  walled : ∃ b ≤ B, ζ.IsSmallOnWall z V H Z (modelConstantsCost d) m b

theorem null_of_zero (div : u ∈ (whole P).Div) (h : ∀ p, 0 < U p → u p = 0) : .X u ∈ (whole P).null U := Tests.Space.cls_eq_zero.1 <|
  Tests.Space.cls_flat ⟨⟨0, zero_mem _, h⟩, 0, zero_mem _, fun p q => neg_eq_zero.2 (h p q)⟩ div

def wall (z V υ : P → ℝ) (j : ℕ) : P → ℝ := υ ⊓ (V - υ) ⊓ (V - j • z)

namespace Factor
variable (x : Factor d m z V B) (F : Family X)

abbrev map (δ : ℝ) : P → P × ℝ := Exact.thin δ ∘ fun q => (id q, x.υ q)

def op (δ : ℝ) (i : F.I) : DegreeFunctionEnd (F.H i) := (δ * F.N i) • lifted (hilbertTest (F.H i) d x.ζ (point V (δ⁻¹ • x.υ)))

def Fits (R δ p : ℝ) : Prop := ∀ i, IsConvex (R • (F.h i).1 - x.H ∘ x.map δ) ∧ IsConvex ((F.h i).1 - (δ * (p * F.N i)) • x.Z ∘ x.map δ)

theorem pulls (δ) : Pulls (x.map δ) := Pulls.id.line (Submodule.smul_mem _ δ⁻¹ x.unit)

variable {x F}

theorem Fits.nef (f : x.Fits F R δ p) (δ0 : 0 < δ) (p0 : 0 < p) {i} {Y : X.Over} (S : Stage Y (F.h i)) :
    R • S.T.H - x.H ∘ x.map δ ∈ S.T.Nef ∧ S.T.H - (δ * (p * F.N i)) • x.Z ∘ x.map δ ∈ S.T.Nef :=
  ⟨S.sub_mem (x.pulls δ x.convex.1) (f i).1, one_smul ℝ S.T.H ▸
    S.sub_mem (Divisors.smul_mem (by have := F.pos i; positivity) (x.pulls δ x.convex.2)) ((one_smul ℝ (F.h i).1).symm ▸ (f i).2)⟩

end Factor

namespace Family
variable (F : Family X)

structure Has (G : (convex P).Convex) : Prop where
  top : Tendsto F.N F.l atTop
  mem (i) : G.1 ∈ Deg (F.H i)

def Nearly (t : F.Tests) (s : Set (P → ℝ)) (a : ℝ) : Prop := ∀ ε > 0, ∃ Λ, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (F.H i)⦄, IsThick E →
  (∀ U ∈ s, Lies U E) → |value (t i) E| ≤ (a + ε) * size (F.h i) E + Λ * gauge (F.h i) θ E

def Always (Φ : ∀ i, DegreeFunctionEnd (F.H i)) (U : P → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∃ Λ, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ (S : Stage Y (F.h i)) ⦃E⦄ (k : IsThick E),
  Lies U E → Within (Φ i) (S.ob k) ((a + ε) * size (F.h i) E + Λ * gauge (F.h i) θ E)

variable {F}

theorem Dom.cone {c} (k : F.Dom c u) (pos : 0 ≤ u) (top : Tendsto F.N F.l atTop) (A : ℝ) : ∃ Λ, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ (S : Stage Y (F.h i)) ⦃E⦄
    (k : IsThick E), A * S.T.mass (S.T.cone u (S.ob k)) ≤ Λ * gauge (F.h i) θ E := ⟨|A| * cost d 1 * (1 + cost d 1) ^ 2, fun θ ⟨θ0, θ1⟩ =>
  ((top.const_div_atTop c).eventually_le_const (half_pos θ0)).mono fun i l Y S E thick => by
    have := cost_twist_constant_pos d 1; have N0 := F.pos i
    have nef : F.h i ∈ (Y.all.rich _).nef := (F.ample i).nef
    obtain ⟨g, rfl, dom⟩ : ∃ g : Deg (F.H i), g.1 = u ∧ Transport.Dom (Y.all.rich _) ((θ / 2) • F.h i) g :=
      ⟨(F.N i)⁻¹ • k.deg i, inv_smul_smul₀ N0.ne' u, .of_le nef (((k.dom i).smul (inv_pos.2 N0).le).congr (by module) rfl) l⟩
    have := S.T.mass_nonneg (S.T.cone g (S.ob thick))
    nth_grw 1 [le_abs_self A]
    grw [S.cone thick pos (dom.of_le nef (by linarith)), along_le_thinAt nef pos dom (by linarith), thinAt_mono nef (half_le_self θ0.le) (by linarith), Transport.gauge,
      ← mul_nonneg θ0.le (size_nonneg (F.h i) E)]
    linarith⟩

end Family

namespace Factor
variable (x : Factor d m z V B) (R1 : 1 ≤ R)
include R1

theorem eventually_mild (δ0 : 0 < δ) : ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃p⦄, F.Has G → 0 < p → x.Fits F R δ p →
    ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ (S : Stage Y (F.h i)), Mild S.T (x.op F δ i) (B * R ^ (m + 1) / p) := by
  obtain ⟨b, ⟨b0, le⟩, h⟩ := x.exact
  filter_upwards [eventually_stage (d := d) (h P _ (x.pulls δ))] with G h X F p has p0 fits
  filter_upwards [((has.top.const_mul_atTop p0).const_mul_atTop δ0).eventually_ge_atTop 1] with i one Y S
  have N0 := F.pos i
  have : (x.ζ.pull id).HasNorm .. := h S (has.mem i) S.fit R R1 (fits.nef δ0 p0 S).1 _ one (fits.nef δ0 p0 S).2
  rw [Exact.Class.pull_id] at this
  replace this := (Mild.of_limit S.div this (by positivity)).smul (mul_pos δ0 N0)
  rw [S.const] at this
  exact this.mono (by grw [← le]; exact le_of_eq (by field_simp))

theorem eventually_wall {j : ℕ} (j1 : 1 ≤ j) : ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃p⦄, F.Has G → 0 < p → x.Fits F R 1 p →
    F.Always (x.op F 1) (wall z V x.υ j) (B * R ^ (m + 1) / p * Real.exp (-j / 4)) := by
  obtain ⟨b, le, h⟩ := x.walled
  obtain ⟨c, ⟨c0, -⟩, A, N₀, h⟩ := h j j1 R R1
  filter_upwards [eventually_stage (d := d) (h P _ (x.pulls 1))] with G h X F p has p0 fits ε ε0
  have dom : F.Dom p⁻¹ (point (V ∘ Prod.fst) Prod.snd ∘ x.map 1) := fun i => by
    have key {u} (c : IsConvex u) := Divisors.add_mem (Divisors.smul_mem (inv_pos.2 p0).le (fits i).2) (Divisors.smul_mem (F.pos i).le (x.pulls 1 c))
    refine ⟨mem_of_eq_of_mem ?_ (key x.dominates.1), mem_of_eq_of_mem ?_ (key x.dominates.2)⟩ <;> ext <;> dsimp <;> field_simp <;> ring
  refine ((dom.smul c0.le).cone (smul_nonneg c0.le fun _ => le_sup_right) has.top (A / p)).imp fun Λ cone θ m => ?_
  filter_upwards [cone θ m, (has.top.const_mul_atTop p0).eventually_ge_atTop N₀] with i cone large Y S E thick lies
  have N0 := F.pos i; have := size_nonneg (F.h i) E
  refine .of_one fun χ test => ?_
  change |(1 * F.N i) • limit _ _ _ _ 0| ≤ _
  rw [limit_apply, ← map_smul]
  refine abs_limit_le ((h S (has.mem i) S.fit (fits.nef one_pos p0 S).1 _ large (by simpa using (fits.nef one_pos p0 S).2)).mono fun n h => ?_)
  replace h : _ * |S.T.op ((x.ζ.pull id).poly (point V ((1 : ℝ)⁻¹ • x.υ)) n) χ _| ≤ _ := h χ test _ ((S.lies thick lies).mono fun _ _ => by simp [wall, Exact.wall, Exact.thin])
  grw [Exact.Class.pull_id, S.mass, le] at h
  grw [← cone S thick, ← ε0.le, Pi.smul_apply, ← S.const, derive_apply S.div, one_mul, smul_eq_mul, abs_mul, abs_of_pos N0]
  exact le_of_mul_le_mul_left ((mul_assoc ..).ge.trans (h.trans_eq (by rw [add_zero]; field_simp))) p0

theorem eventually_thin (δ0 : δ ∈ Ioc 0 1) : ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃p⦄, F.Has G → 0 < p → x.Fits F R 1 p → x.Fits F R δ p →
    F.Dom p⁻¹ x.υ⁺ → F.Always (x.op F 1 - x.op F δ) (δ • V - x.υ⁺) 0 := by
  choose c c0 A N₀ h using fun e : ℕ => x.thin δ δ0 R R1 (1 / (e + 1)) (by positivity)
  filter_upwards [eventually_countable_forall.2 fun e => eventually_stage (d := d) (h e P _ (Pulls.id.line x.unit))] with G h X F p has p0 one fits dom ε ε0
  obtain ⟨e, le⟩ := exists_nat_one_div_lt (mul_pos p0 ε0)
  refine ((dom.smul (c0 e).le).cone (smul_nonneg (c0 e).le (posPart_nonneg _)) has.top (A e / p)).imp fun Λ cone θ m => ?_
  filter_upwards [cone θ m, (has.top.const_mul_atTop p0).eventually_ge_atTop (N₀ e)] with i cone large Y S E thick lies
  have N0 := F.pos i; have := size_nonneg (F.h i) E
  have line : S.T.Dom (p * F.N i)⁻¹ x.υ⁺ := by
    have k : Dom _ ((p * F.N i)⁻¹ • F.h i) _ := ((dom.dom i).smul (inv_pos.2 N0).le).congr (by module) rfl
    rw [Tests.Objects.Dom, S.polar, ← inv_smul_smul₀ N0.ne' x.υ⁺]
    exact ⟨S.nef.2 ⟨k.1, ((p * F.N i)⁻¹ • F.h i + (F.N i)⁻¹ • dom.deg i).2⟩, S.nef.2 ⟨k.2, ((p * F.N i)⁻¹ • F.h i - (F.N i)⁻¹ • dom.deg i).2⟩⟩
  refine .of_one fun χ test => ?_
  change |(1 * F.N i) • limit _ _ _ _ 0 - (δ * F.N i) • limit _ _ _ _ 0| ≤ _
  rw [limit_apply, limit_apply, ← map_smul, ← map_smul, ← map_sub]
  refine abs_limit_le ((h e S (has.mem i) S.fit _ large (by rintro _ (rfl | rfl); exacts [one.nef one_pos p0 S, fits.nef δ0.1 p0 S]) line).mono fun n h => ?_)
  replace h : |S.T.op (_ • (x.ζ.pull id).poly (point V ((1 : ℝ)⁻¹ • x.υ)) n - _ • (x.ζ.pull id).poly (point V (δ⁻¹ • x.υ)) n) χ _| ≤ _ := h χ test _ (S.lies thick lies)
  grw [Exact.Class.pull_id, S.mass, le.le] at h
  grw [← cone S thick]
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h.trans_eq (by rw [zero_add]; field_simp; rfl))) p0
  nth_rw 1 [← abs_of_pos p0, ← abs_mul]
  simp [← S.const, derive_apply S.div, -abs_mul]; ring_nf

omit R1 in
theorem eventually_pole (δ0 : 0 < δ) (valid : x.ζ.IsValid m) (div : V ∈ (whole P).Div) : ∀ᶠ T in (whole P).rich, ∀ j, T.Null (-x.υ) (x.ζ.poly (point V (δ⁻¹ • x.υ)) j) :=
  eventually_countable_forall.2 fun j => Tests.Space.eventually_null (multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun t i => Ideal.mul_mem_right _ _ <|
    null_of_zero ((valid j t i).first (Exact.point_div div (Submodule.smul_mem _ _ x.unit)) le_sup_right) fun p q => by
      have : δ⁻¹ * x.υ p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_pos.1 q).le
      simp [Exact.Term.first, point, this, show 0 ≤ t.e p from (valid j t i).nonneg p]))
    (Tests.Space.mem_div (Y := whole P) (Divisors.unit_mem (neg_mem x.unit)))

end Factor

variable {k : List (Factor d m z V B)} {l : List (P → ℝ)}

variable (k l) in
abbrev lines : List (P → ℝ) := k.map (·.υ) ++ l

namespace Family
variable (F : Family X) (k l)

def exact (δ : ℝ) : F.Tests := fun i =>
  .proj 0 ∘ₗ ((l.map fun υ => F.N i • derive (F.H i) (Cox.const d 0) (.X υ⁺)).prod * (k.map (·.op F δ i)).prod)

theorem exact_eq (i) : F.exact k l δ i = (F.N i ^ l.length * (δ * F.N i) ^ k.length) •
    (.proj 0 ∘ₗ derive (F.H i) (Cox.const d 0) (points l) ∘ₗ lifts V d (F.H i) (k.map fun x => (x.ζ, δ⁻¹ • x.υ))) := by
  have {ι : Type} (c : ℝ) (f : ι → DegreeFunctionEnd (F.H i)) (l : List ι) : (l.map (c • f ·)).prod = c ^ l.length • (l.map f).prod := by
    simpa using! (List.smul_prod (l.map f) c).symm
  simp only [exact, Factor.op, this, smul_mul_smul_comm, LinearMap.comp_smul, points, lifts, map_list_prod, List.map_map]; rfl

structure Fits (R δ p : ℝ) : Prop where
  mem : p ∈ Ioc 0 1
  factor : ∀ x ∈ k, x.Fits F R δ p
  line : ∀ υ ∈ lines k l, F.Dom p⁻¹ υ⁺

structure IsExact (R δ : ℝ) : Prop where
  norm {p : ℝ} : F.Fits k l R δ p → F.Nearly (F.exact k l δ) ∅ ((B * R ^ (m + 1) / p) ^ (l.length + k.length))
  wall {p : ℝ} : F.Fits k l R 1 p → ∀ j ≥ (1 : ℕ), ∀ υ ∈ lines k l,
    F.Nearly (F.exact k l 1) {wall z V υ j} ((B * R ^ (m + 1) / p) ^ (l.length + k.length + 1) * Real.exp (-j / 4))
  thin {p : ℝ} : F.Fits k l R 1 p → F.Fits k l R δ p → F.Nearly (F.exact k l 1 - F.exact k l δ) {δ • V - x.υ⁺ | x ∈ k} 0
  pole {p : ℝ} : F.Fits k l R δ p → (∀ x ∈ k, x.ζ.IsValid m) → V ∈ (whole P).Div → ∀ υ ∈ lines k l, F.Nearly (F.exact k l δ) {-υ} 0

end Family

set_option maxHeartbeats 800000 in
variable (d) in
theorem eventually_exact : ∀ᶠ B : ℝ in atTop, ∀ ⦃P : Type⦄ [Divisors P] ⦃m⦄ ⦃z V : P → ℝ⦄ (k : List (Factor d m z V B)) ⦃l⦄, (∀ υ ∈ l, υ ∈ units P) → ∀ R ≥ 1, ∀ δ ∈ Ioc 0 1,
    ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄, F.Has G → F.IsExact k l R δ := by
  obtain ⟨n, price⟩ := Tests.Sheaves.price_exists_degreeNormBound_eq_pow (Cox.const d 0)
  filter_upwards [eventually_ge_atTop (2 ^ n : ℝ), eventually_ge_atTop 1] with B large B1 P _ m z V k l unit R R1 δ δ0
  have all {α β : Type _} {f : Filter β} (l : List α) {p : α → β → Prop} := (l.finite_toSet.eventually_all (l := f) (p := p)).2
  filter_upwards [all k fun x _ => x.eventually_mild R1 one_pos, all k fun x _ => x.eventually_mild R1 δ0.1, all k fun x _ => x.eventually_thin R1 δ0,
    all k fun x _ => (eventually_countable_ball (to_countable (Ici 1))).2 fun _ => x.eventually_wall R1, Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) Divisors.majorant_mem),
    all l fun υ i => eventually_stage (d := d) (Tests.Space.eventually_null (Fibres.points_null (List.mem_singleton_self υ) (unit υ i)) (Fibres.unit_div (unit υ i))),
    all k fun x _ => eventually_imp_distrib_left.2 fun h : _ ∧ _ => eventually_stage (d := d) (x.eventually_pole δ0.1 h.1 h.2),
    all l fun υ i => eventually_stage (d := d) (Tests.Space.eventually_null (null_of_zero (U := -υ) (Fibres.unit_div (unit υ i)) fun _ q => max_eq_right (neg_pos.1 q).le)
      (Tests.Space.mem_div (Y := whole P) (Divisors.unit_mem (neg_mem (unit υ i)))))] with G thick mild thin wall maj null pole other X F has
  have stage i (Y : X.Over) := nonempty_stage (Y := Y) (F.ample i) (Fibres.deg_le (has.mem i) maj)
  have more {δ p} (f : F.Fits k l R δ p) : B / p ≤ B * R ^ (m + 1) / p := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ R1)) f.1.1.le
  have one {δ p} (f : F.Fits k l R δ p) := ((one_le_div f.1.1).2 (f.1.2.trans B1)).trans (more f)
  have spare {δ p i} (f : F.Fits k l R δ p) {Y : X.Over} (S : Stage Y (F.h i)) υ (j : υ ∈ l) :
      Mild S.T (F.N i • derive (F.H i) (Cox.const d 0) (.X υ⁺)) (B * R ^ (m + 1) / p) := by
    have p0 := f.1.1; have N0 := F.pos i
    have dom := ((f.line υ (List.mem_append_right _ j)).smul p0.le).mono mul_inv_le_one
    refine (Mild.smul (a := (F.N i * p)⁻¹ * 2 ^ n) (S.const ▸ .of_norm S.div (fun c χ t M _ => ?_) (by positivity)) N0).mono
      ((more f).trans' (by grw [← large]; exact le_of_eq (by field_simp)))
    have := (Tests.Sheaves.thick_top.isTest_smul (u := F.N i • p • υ⁺) t le_rfl (by
      rw [Tests.Objects.Dom, S.polar]
      exact ⟨S.nef.2 ⟨(dom i).1, ((1 : ℝ) • F.h i + dom.deg i).2⟩, S.nef.2 ⟨(dom i).2, ((1 : ℝ) • F.h i - dom.deg i).2⟩⟩) (F.N i * p)⁻¹).le (M := M) trivial
    rwa [smul_smul (F.N i), inv_smul_smul₀ (by positivity), price _ S.const, mul_one, abs_of_pos (a := _⁻¹) (by positivity), ← mul_assoc] at this
  have value {i x} {Y : X.Over} {S : Stage Y (F.h i)} {E} {t : IsThick E} {Φ : DegreeFunctionEnd (F.H i)} (w : Within Φ (S.ob t) x) : |value (.proj 0 ∘ₗ Φ) E| ≤ x := by
    have := w one_pos S.test; rwa [S.chi, one_mul] at this
  refine ⟨fun {p} f ε ε0 => ⟨0, fun θ _ => ?_⟩, fun {p} f j j1 υ line ε ε0 => ?_, fun {p} f g ε ε0 => ?_,
    fun {p} f valid div υ line ε ε0 => ⟨0, fun _ _ => ?_⟩⟩ <;> have b1 := one f <;> have b0 := one_pos.trans_le b1
  · filter_upwards [all k fun x i => mild x i has f.1.1 (f.2 x i)] with i mild Y E t _
    obtain ⟨S⟩ := stage i Y
    have k := Mild.prod (mild · · S)
    grw [Family.exact, value (t := t) ((Mild.prod (spare f S)).3 k.1 (k.within _)), S.mass, pow_add _ l.length]
    linarith [mul_nonneg ε0.le (size_nonneg (F.h i) E)]
  · obtain ⟨x, mem, rfl⟩ | mem := (List.mem_append.1 line).imp_left List.mem_map.1
    · obtain ⟨Λ, wall⟩ := wall x mem j j1 has f.1.1 (f.2 x mem) (ε / (B * R ^ (m + 1) / p) ^ (l.length + k.length)) (div_pos ε0 (pow_pos b0 _))
      refine ⟨(B * R ^ (m + 1) / p) ^ (l.length + k.length) * Λ, fun θ m => ?_⟩
      filter_upwards [all k fun x i => thick x i has f.1.1 (f.2 x i), wall θ m] with i mild wall Y E t lies
      obtain ⟨S⟩ := stage i Y
      refine (value ((Mild.prod (spare f S)).3 (Mild.prod (mild · · S)).1 (Mild.factor S.div b1 (mild · · S) mem (wall S t (lies _ rfl))))).trans_eq ?_
      generalize B * R ^ (_ + 1) / p = b at b0 ⊢; field_simp; ring
    refine ⟨0, fun θ _ => (all k fun x i => thick x i has f.1.1 (f.2 x i)).mono fun i mild Y E t lies => ?_⟩
    obtain ⟨S⟩ := stage i Y
    refine (value (t := t) ((Mild.prod (mild · · S)).right S.div (Mild.factor (x := 0) S.div b1 (spare f S) mem (.of_one fun χ test => ?_)))).trans ?_
    · have : S.T.op (.X υ⁺ * 1) χ (S.ob t) = 0 := null υ mem S (has.mem i) (test.mono (by simp)) ((S.lies t (lies _ rfl)).mono fun _ _ => by simp [Layers.wall])
      rw [mul_one] at this; simp [← S.const, derive_apply S.div, this]
    have := size_nonneg (F.h i) E; have := f.1.1; simp; positivity
  swap
  · filter_upwards [all k fun x i => mild x i has f.1.1 (f.2 x i)] with i mild Y E t lies
    obtain ⟨S⟩ := stage i Y
    have := size_nonneg (F.h i) E; have lies := S.lies t (lies _ rfl)
    obtain ⟨x, mem, rfl⟩ | mem := (List.mem_append.1 line).imp_left List.mem_map.1
    · refine (value (t := t) ((Mild.prod (spare f S)).3 (Mild.prod (mild · · S)).1 (Mild.factor S.div b1 (mild · · S) mem (.smul (x := 0) (fun c χ _ test =>
        (congrArg abs (limit_apply ..)).trans_le (abs_limit_le (.of_forall fun j => ?_))) (mul_pos δ0.1 (F.pos i)).le)))).trans (by simp; positivity)
      rw [← S.const, derive_apply S.div, pole x mem ⟨valid x mem, div⟩ S (has.mem i) j (test.mono (by simp)) lies]; simp
    refine (value (t := t) ((Mild.prod (mild · · S)).right S.div (Mild.factor (x := 0) S.div b1 (spare f S) mem (.of_one fun χ test => ?_)))).trans (by simp; positivity)
    simp [← S.const, derive_apply S.div, show S.T.op (.X υ⁺) χ (S.ob t) = 0 from other υ mem S (has.mem i) (test.mono (by simp)) lies]
  choose! Λ thin using fun x i => thin x i has f.1.1 (f.2 x i) (g.2 x i) (f.3 _ (List.mem_append_left _ (List.mem_map_of_mem i)))
    (ε / (B * R ^ (m + 1) / p) ^ (l.length + k.length) / (k.length + 1)) (div_pos (div_pos ε0 (pow_pos b0 _)) (by positivity))
  refine ⟨(B * R ^ (m + 1) / p) ^ (l.length + k.length) * (k.map Λ).sum, fun θ m => ?_⟩
  filter_upwards [all k fun x i => thick x i has f.1.1 (f.2 x i), all k fun x i => mild x i has f.1.1 (g.2 x i), all k (thin · · θ m)] with i thick mild thin Y E t lies
  obtain ⟨S⟩ := stage i Y
  have := size_nonneg (F.h i) E
  refine ((value ((Mild.prod (spare f S)).3 (sub_mem (Mild.prod (thick · · S)).1 (Mild.prod (mild · · S)).1)
    (Mild.change S.div b1 (thick · · S) (mild · · S) fun x i => thin x i S t (lies _ ⟨x, i, rfl⟩)))).trans_eq' ?_).trans ?_
  · rw [mul_sub]; rfl
  generalize B * R ^ (_ + 1) / p = b at b0 ⊢
  simp only [List.sum_map_add, List.sum_map_mul_right, List.map_const', List.sum_replicate, nsmul_eq_mul, zero_add]
  nth_grw 1 [lt_add_one (k.length : ℝ)]
  exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Summit.Layers
