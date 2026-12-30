import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.ThickWallTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Tests.Space (mem_div)
open FormsAsCovers.Near (NormOn)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars derive)
open Layers (limit)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {b : Band P} {c ε : ℝ} {C : P → ℝ} {θ : ℕ → Tests.Poly P} {a : ℝ}

variable (d b) in
def Away (H : (convex P).Convex) (C : P → ℝ) (s : Set (P → ℝ)) (Φ : (P → ℝ) → (Deg H → ℝ) → ℝ → Prop) : Prop :=
  ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄ ⦃E : (F.axes H).Mod R⦄,
    IsAmple (F.rich H) h → IsConvex (h.1 - b.U) → Sits b.z C E → (∀ C ∈ s, Lies C E) → Φ h E.obj.chi (size h E)

open Grand.GradedComplexes FormsAsCovers.Tests.Mods in
variable (d b) in
theorem eventually_away (div : C ∈ (whole P).Div) (l : ℕ) : ∀ᶠ H in polars P, ∀ ⦃s Φ⦄, Always d H (b.U + (l : ℝ) • b.z) (insert (C - (l : ℝ) • b.z) s) Φ →
    Away d b H C s fun h => Φ (h + (l : ℝ) • b.z) := by
  have dz := mem_div (Y := whole P) b.convex_z
  filter_upwards [Fibres.polars_mem dz, Fibres.polars_mem (Tests.Space.sup_div (sub_mem div (Submodule.smul_mem _ (l : ℝ) dz)) (zero_mem _))]
    with H mz mC s Φ k A _ F R _ _ _ h E am u sits on
  let K := F.cox H; let z : Deg H := ⟨_, mz⟩; let G : Deg H := ⟨_, mC⟩
  have z0 : 0 ≤ K.ord z := le_sup_right.trans b.eq.le; have G0 : 0 ≤ K.ord G := le_sup_right
  have off (n : ℕ) : Tests.Mods.Avoids (K.form ((n : ℝ) • z)) E.obj := by rw [K.form_smul z0, ← K.deg_ord z]; exact sits.off.pow n
  have same : size (h + (l : ℝ) • z) E = size h E := by
    rw [size_eq_sum, size_eq_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simpa only [Tests.Mods.row_tw, Cox.form_g, Nat.cast_smul_eq_nsmul, smul_add, mul_smul] using (isSize_row (n • h)).iso (off (n * l)).iso.symm
  refine same ▸ k (h := h + (l : ℝ) • z) (am.imp fun _ => .imp_right fun k => (IsConvex.add k (b.convex_z.const_mul l.cast_nonneg)).congr fun _ => by simp [z]; ring)
    (u.congr fun _ => by simp [z]) sits.1 (Set.forall_mem_insert.2 ⟨?_, on⟩)
  have l0 : 0 ≤ K.ord ((l : ℝ) • z) := smul_nonneg l.cast_nonneg z0
  obtain ⟨n, dead⟩ := Grand.GradedComplexes.nil_iff.1 ((K.liesOn_ord (C := Cox.const d 0) (g := G + (l : ℝ) • z) (add_nonneg G0 l0)).1
    (sits.lies.mono fun p _ => sub_le_iff_le_add.1 (le_max_left ..)))
  rw [K.form_add G0 l0, mul_pow, Grand.GradedComplexes.kills_mul] at dead
  rw [Lies, ← Sheaves.liesOn_sup_zero]
  exact (K.liesOn_ord (C := Cox.const d 0) G0).2 (Grand.GradedComplexes.nil_iff.2 ⟨n, ((off l).pow n).eq_zero dead⟩)

variable (d b θ a) in
def Faint (C : P → ℝ) : Prop := ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → T.H - b.U ∈ T.Nef →
  ∀ᶠ j in atTop, NormOn T (fun M => T.LiesOn C M ∧ T.mass (T.cone b.z M) = 0) (θ j) a

def LinePolynomialData.Converges (x : LinePolynomialData d b) : Prop := ∃ A, ∀ ε > 0, ∃ π, Broad d b.U ∅ (fun _ => π) A ∧ Faint d b (x.θ · - π) ε (b.V - x.υ ⊔ 0)

theorem faint_zero (p : 0 ≤ a) : Faint d b 0 a C := .of_forall fun T _ _ => .of_forall fun _ _ _ t M _ => by have := t.2; have := T.mass_nonneg M; simp; positivity

variable (k : List (LinePolynomialData d b)) {f g : LinePolynomialData d b → ℕ → Tests.Poly P}

def strict (c : ℝ) : P → ℝ := b.V - c⁻¹ • top k

theorem concave_strict (c0 : 0 < c) : IsConvex (-strict k c) := (b.concave.add ((convex_top k).const_mul (inv_pos.2 c0).le)).congr fun _ => by dsimp [strict]; ring

theorem under_strict (c0 : 0 < c) (l : ℕ) : b.Under l c (strict k c - (l : ℝ) • b.z) (lines k) := by
  refine ⟨((concave_strict k c0).add (b.convex_z.const_mul l.cast_nonneg)).congr fun _ => by dsimp; ring, fun p (q : 0 < b.V p - c⁻¹ * top k p - l * b.z p) =>
    ⟨sub_le_sub_right (sub_le_self _ (mul_nonneg (inv_pos.2 c0).le (le_top k p).1)) _, ?_⟩⟩
  rintro _ ⟨x, m, rfl⟩
  exact ((le_top k p).2 x m).trans_lt ((inv_mul_lt_iff₀ c0).1 (by linarith [mul_nonneg l.cast_nonneg (b.z_eq p ▸ le_max_right (b.a p) 0)]))

theorem away_zero {s} {t : ∀ H : (convex P).Convex, Test H} (h : ∀ ε > 0, ∀ᶠ H in polars P, Away d b H C s fun _ χ m => |t H χ| ≤ ε * m) :
    ∀ᶠ H in polars P, Away d b H C s fun _ χ _ => t H χ = 0 := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => h (1 / (n + 1)) (by positivity)] with H all A _ F R _ _ _ h E am u sits on
  simpa using ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _) (all · am u sits on)

variable {k}

theorem away_change {A : ℝ} (one : 1 ≤ A) (h : ∀ x ∈ k, Broad d b.U ∅ (f x) A ∧ Broad d b.U ∅ (g x) A ∧ Faint d b (f x - g x) a (b.V - x.υ ⊔ 0)) :
    ∀ᶠ H in polars P, Away d b H (strict k 1) ∅ fun _ χ m => |product d H k f χ - product d H k g χ| ≤ A ^ k.length * k.length * a * m := by
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun x m => Eventually.and (h x m).1 (Eventually.and (h x m).2.1 (h x m).2.2))]
    with H all _ _ F R _ _ _ h E am u sits _
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out sits.1
  have nef := S.above b.convex.1 u
  have near (x : LinePolynomialData d b) (m : x ∈ k) : Layers.Within (limit H (Cox.const d 0) (f x) - limit H (Cox.const d 0) (g x)) M (a * S.T.mass M) := by
    have on : Lies (b.V - x.υ ⊔ 0) E := sits.3.mono fun p _ => sub_le_sub_left (by simpa using ⟨(le_top k p).2 x m, (le_top k p).1⟩) _
    rw [← limit_sub, ← S.const]
    exact within_limit S.div (((all x m).2.2 S.fit nef).mono fun j h c χ t =>
      (h t ⟨S.lies.2 (e ▸ on), S.off.2 (e ▸ (sits.iso (Cox.outIso E).symm).2)⟩).trans_eq (by ring))
  replace near := Layers.Mild.change (f := fun x : LinePolynomialData d b => limit H (Cox.const d 0) (f x)) (g := fun x : LinePolynomialData d b => limit H (Cox.const d 0) (g x)) S.div one
    (fun x m => S.broad ((all x m).1 S.fit nef) (by positivity)) (fun x m => S.broad ((all x m).2.1 S.fit nef) (by positivity)) near
  have := near one_pos (S.test fun _ => True)
  rw [S.chi, mass, chi] at this
  exact this.trans_eq (by simp [mul_assoc])

section
variable (fat : ∀ x ∈ k, x.IsFat c (f x)) (c0 : 0 < c)
include fat c0

theorem away_norm : ∀ᶠ H in polars P, Away d b H (strict k c) ∅ fun h χ m =>
    ∀ K : ℕ+, (∀ x ∈ k, IsConvex (h - (K : ℝ) • (x.υ ⊔ 0))) → |product d H k f χ| ≤ ((b.B + 1) / K) ^ k.length * m := by
  choose l each using fun K : ℕ+ => (eventually_abs_product_le_thickWall fat (K := K) (mod_cast K.2)).exists
  filter_upwards [eventually_countable_forall.2 fun K => (each K (under_strict k c0 _)).and (eventually_away d b (Exact.div_of_concave (concave_strict k c0)) (l K))]
    with H all A _ F R _ _ _ h E am u sits on K long
  obtain ⟨norm, away⟩ := all K
  rw [Set.singleton_def] at norm
  exact away norm am u sits on fun x m => ((long x m).add (b.convex_z.const_mul (l K).cast_nonneg)).congr fun _ => by dsimp; ring

theorem away_fibre {x} (m : x ∈ k) (e : Bool) : ∀ᶠ H in polars P, Away d b H (strict k c) {bif e then x.υ else -x.υ} fun _ χ _ => product d H k f χ = 0 :=
  away_zero (t := (product d · k f)) fun _ p => let ⟨l, h⟩ := (eventually_ends fat m e p).exists
    (Eventually.and (h (under_strict k c0 l)) (eventually_away d b (Exact.div_of_concave (concave_strict k c0)) l)).mono fun _ h => h.2 (Set.pair_comm .. ▸ h.1)

end

variable (plain : ∀ x ∈ k, x.IsFat 1 x.θ)
include plain

theorem away_finite (conv : ∀ x ∈ k, x.Converges) (ε0 : 0 < ε) : ∃ π, ∀ᶠ H in polars P,
    Away d b H (strict k 1) ∅ fun _ χ m => |global k H χ - derive H (Cox.const d 0) π χ 0| ≤ ε * m := by
  obtain ⟨A₀, big, broad⟩ := exists_broad plain
  choose! B conv using conv
  obtain ⟨A, le, all⟩ := ((eventually_ge_atTop A₀).and (k.finite_toSet.eventually_all.2 fun x _ => eventually_ge_atTop (B x))).exists
  obtain ⟨η, η0, small⟩ := (Hall.Angles.Ordinary.small_mul (A ^ k.length * k.length) ε0).exists_gt
  choose! π first second using fun x m => conv x m η η0
  exact ⟨(k.map π).prod, (away_change (g := fun x _ => π x) (b.one_le.trans (big.trans le)) fun x m => ⟨(broad x m).mono le, (first x m).mono (all x m), second x m⟩).mono
    fun H h _ _ _ _ _ _ _ _ E am u s on => (congrArg (|global k H E.obj.chi - · E.obj.chi|) (product_const (d := d) (k := k) π)).ge.trans
      ((h am u s on).trans (mul_le_mul_of_nonneg_right small.le (size_nonneg ..)))⟩

theorem exists_finiteTest : ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] (F : Filtration (convex P) d A) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    ∃ t : (F.axes H).Mod R → ℝ, IsGlued k b.z b.V (strict k 1) (global k H) t := by
  filter_upwards [Fibres.polars_mem (mem_div (Y := whole P) b.convex.1), k.finite_toSet.eventually_all.2 fun _ m => away_fibre plain one_pos m true,
    exists_isGlued k b.convex_z (le_sup_right.trans b.eq.le) b.concave (Exact.div_of_concave (concave_strict k one_pos)) (by simp [strict])] with H mU zero glue A _ F R _ _ _
  obtain ⟨h, am, u⟩ := exists_above F b.convex.1 mU
  exact glue F R _ fun x m E s i o => zero x m am u ⟨s.1, s.2, i⟩ (by simpa)

variable (low : IsConvex (b.U - b.z))
include low

theorem eventually_finiteTest : ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄
    ⦃t : (F.axes H).Mod R → ℝ⦄, IsAmple (F.rich H) h → IsConvex (h.1 - b.U) → IsGlued k b.z b.V (strict k 1) (global k H) t → ∀ K : ℕ+,
      (∀ x ∈ k, IsConvex (h.1 - (K : ℝ) • (x.υ ⊔ 0))) → ∀ E, Sits b.z b.V E → |t E| ≤ 4 ^ Cox.const d 0 * ((b.B + 1) / K) ^ k.length * size h E := by
  have := b.one_le
  filter_upwards [away_norm plain one_pos, eventually_compare k b.convex_z (le_sup_right.trans b.eq.le) b.concave (Exact.div_of_concave (concave_strict k one_pos))
    (by simp [strict])] with H norm compare A _ F R _ _ _ h t am u glued K long
  simpa using compare 0 am ((u.add low).congr (by simp)) glued (((b.B + 1) / K) ^ k.length) (by positivity)
    (fun E s on => by simpa using norm am u ⟨s.1, s.2, on⟩ (fun _ => False.elim) K long) fun _ _ E _ _ => by
      have := size_nonneg h E; rw [LinearMap.zero_apply, abs_zero]; positivity

theorem eventually_finite_test_eq_product (fat : ∀ x ∈ k, x.IsFat c (f x)) (c0 : 0 < c) (off : ∀ x ∈ k, ∀ ε > 0, Faint d b (f x - x.θ) ε (b.V - x.υ ⊔ 0)) :
    ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃t : (F.axes H).Mod R → ℝ⦄,
      IsGlued k b.z b.V (strict k 1) (global k H) t → ∀ E, Sits b.z (strict k c) E → t E = product d H k f E.obj.chi := by
  obtain ⟨⟨A, big, first⟩, A', -, second⟩ := And.intro (exists_broad fat) (exists_broad plain)
  have same := away_zero (d := d) (b := b) (C := strict k 1) (s := ∅) (t := fun H => product d H k f - global k H) fun ε ε0 => by
    obtain ⟨η, η0, small⟩ := (Hall.Angles.Ordinary.small_mul (max A A' ^ k.length * k.length) ε0).exists_gt
    exact (away_change (le_max_of_le_left (b.one_le.trans big)) fun x m => ⟨(first x m).mono (le_max_left ..), (second x m).mono (le_max_right ..), off x m η η0⟩).mono
      fun _ h _ _ _ _ _ _ _ _ _ am u s on => (h am u s on).trans (mul_le_mul_of_nonneg_right small.le (size_nonneg ..))
  filter_upwards [same, Fibres.polars_mem (mem_div (Y := whole P) b.convex.1), k.finite_toSet.eventually_all.2 fun _ m => away_fibre fat c0 m true,
    eventually_compare k b.convex_z (le_sup_right.trans b.eq.le) (concave_strict k c0) (Exact.div_of_concave (concave_strict k one_pos))
      fun p _ => by simpa [strict, c0] using (le_top k p).1] with H same mU zero compare A _ F R _ _ _ t glued
  obtain ⟨h, am, u⟩ := exists_above F b.convex.1 mU
  simpa [sub_eq_zero] using compare (product d H k f) am ((u.add low).congr (by simp))
    (glued.mono (fun p _ => by simpa [strict, c0] using (le_top k p).1) fun _ _ => le_rfl) 0 le_rfl
    (fun E s on => by simpa [abs_sub_comm (global k H _)] using same am u ⟨s.1, s.2, on⟩ fun _ => False.elim) fun x m E s on => by simpa using zero x m am u s (by simpa)

end FormsAsCovers.Summit.Far.Scales
