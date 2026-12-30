import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.GraphTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.UnionOfSupports
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open Fibres (polars)
open Layers (Family)
open Layers.Family (inf_mem)

variable {P : Type} [Divisors P] {d l : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {E : Y.Cx H} {b : Band P} {w a : ℝ} {U W : P → ℝ}

theorem thick_on_majorant_of_thick (k : IsThick E) : IsThickOnMajorant E := by
  have am : IsAmple (Y.all.rich H) (Y.all.axes H).h := ⟨1, one_pos, by simp⟩
  refine (thick_on_majorant_iff am).2 ((Layers.tendsto_along am k Exact.direction_nonneg).congr' (eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) => ?_))
  dsimp only; rw [size_res, Tests.Cox.form_g]
  exact (congrArg (loss _ _ · E) (ite_eq_left (smul_nonneg p.le (Exact.direction_nonneg (L := H))))).symm

theorem lies_of_layers_lies : Layers.Lies U E → Lies U E := fun ⟨G, c, p, l, dead⟩ => let ⟨n, le⟩ := exists_nat_ge c
  ⟨n, (Y.all.cox H).killed_ob_iff.2 ⟨G, p, l.trans ((smul_le_smul_of_nonneg_right le (posPart_nonneg U)).trans fun x => by simp [posPart_def, mul_max_of_nonneg]), dead⟩⟩

theorem polars_above {Φ : (convex P).Convex → Prop} (h : ∀ᶠ H in polars P, Φ H) : ∀ᶠ G in polars P, ∀ H, G.1 ∈ Deg H → Φ H :=
  let ⟨_, c, h⟩ := Fibres.exists_polar h; (Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) c)).mono fun _ m _ k => h _ (Fibres.deg_le k m)

variable (b) in
structure Band.Fits (k : List (LinePolynomialData d b)) (F : Family X) (p : ℝ) : Prop where
  pos : 0 < p
  polar : ∀ᶠ i in F.l, IsConvex ((F.h i).1 - b.U) ∧ IsConvex ((F.h i).1 - (p * F.N i) • b.Z)
  fibre : b.a ∈ F.base
  band : b.V ∈ F.base
  lines : ∀ x ∈ k, x.υ ∈ F.base

variable {k : List (LinePolynomialData d b)}

namespace Band.Fits
variable {F : Family X} {p : ℝ} (f : b.Fits k F p) (m : U ∈ F.base)
include f m

theorem inner : inner k U ∈ F.base := inf_mem m <| sub_mem (by rw [ofNat_smul_eq_nsmul]; exact nsmul_mem f.fibre 3) <|
  List.foldrRecOn (motive := (· ∈ F.base)) _ _ (zero_mem _) fun u m x i => by
    rw [← neg_neg (x.υ ⊔ u), neg_sup]; exact neg_mem (inf_mem (neg_mem (f.lines x i)) (neg_mem m))

theorem outer {x : LinePolynomialData d b} (i : x ∈ k) : x.outer U ∈ F.base :=
  have z : b.z ∈ F.base := b.eq ▸ F.posPart f.fibre; inf_mem (inf_mem m (sub_mem (f.lines x i) z)) (sub_mem (sub_mem f.band z) (f.lines x i))

end Band.Fits

section
variable {t : ∀ H : (convex P).Convex, Test H} {s : Set (P → ℝ)}
  (h : ∀ᶠ H in polars P, Always d H b.U s fun h χ m => ∀ N ≥ (1 : ℝ), IsConvex (h - N • b.Z) → N ^ k.length * |t H χ| ≤ a * m)
include h

theorem eventually_family : ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃p⦄, F.Has G → b.Fits k F p → ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (F.H i)⦄,
    IsThick E → (∀ U ∈ s, Layers.Lies U E) → |value (F.N i ^ k.length • t (F.H i)) E| ≤ a / p ^ k.length * size (F.h i) E :=
  (polars_above h).mono fun G h X F p has fits => ((has.top.const_mul_atTop fits.pos).eventually_ge_atTop 1).mp <| fits.polar.mono fun i polar one Y E thick on => by
    have := fits.pos; have := F.pos i
    rw [value, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_assoc, ← mul_pow]
    exact h _ (has.mem i) (F := Y.all) (F.ample i) polar.1 (thick_on_majorant_of_thick thick) (lies_of_layers_lies <| on · ·) _ one polar.2

theorem eventually_on : ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃p D W⦄, F.Has G → b.Fits k F p → F.Small D → W ∈ F.base → (∀ U ∈ s, W ≤ U) →
    F.HasDeepNormOnLayer (fun i => F.N i ^ k.length • t (F.H i)) D W (a / p ^ k.length) :=
  (eventually_family h).mono fun _ h _ F _ _ _ has fits small m le => Family.Nearly.on (s := s) (fun _ p => ⟨0, fun _ _ => (h has fits).mono fun i h _ E thick on => by
    linarith [h thick on, mul_nonneg p.le (size_nonneg (F.h i) E)]⟩) small m (posPart_mono <| le · ·)

end

variable (k) in
theorem eventually_infinity {J : Type} [Countable J] {β : J → ℂ} {C : J → P → ℝ} (w0 : 0 ≤ w) (good : ∀ j, b.Good (β j) w l) (holds : ∀ j, b.Holds (b.sector (β j) w l) (C j)) :
    ∀ᶠ G in polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃p D W M⦄, F.Has G → b.Fits k F p → F.Small D → W ∈ F.base → M ∈ F.base → 0 ≤ M → (∀ j, C j ∈ F.base) →
      (∀ q, 0 < W q → ∀ x ∈ k, W q ≤ b.V q - b.z q - x.υ q) → (∀ ε > 0, ∃ s : Finset J, ∀ q, ε * M q < W q → ∃ j ∈ s, W q ≤ C j q) →
      ∀ a ≥ 0, (∀ j, F.HasDeepNormOnLayer (fun i => F.N i ^ k.length • single k (F.H i) (β j)) D (W ⊓ inner k (C j)) a) →
        F.HasDeepNormOnLayer (fun i => F.N i ^ k.length • global k (F.H i)) D W (290 * Layers.price d ^ 5 * (a + b.error k.length w l / p ^ k.length)) := by
  have := k.finite_toSet.to_subtype; have B1 := b.one_le
  filter_upwards [eventually_countable_forall.2 fun j => eventually_on (t := fun H => single k H (β j) - global k H) (eventually_inner k (good j) (holds j)),
    eventually_countable_forall.2 fun j => k.finite_toSet.eventually_all.2 fun _ m => eventually_on (t := global k) (eventually_outer k (good j) (holds j) m),
    eventually_family (k := k) (t := global k) ((eventually_norm (k := k) (Z := fun _ => b.Z) b.convex.1 (zero_le_one.trans B1) fun x _ => ⟨b.convex.2, x.exact⟩).mono
      fun _ h _ _ _ _ _ _ _ _ _ am u thick on N one z => h am u thick on N one fun _ _ => z)]
    with G first second crude X F p D W M has fits small mW mM M0 mC strict cover a a0 bound
  have p0 := fits.pos
  let U (j : J) (x : Option {x | x ∈ k}) := x.elim (W ⊓ inner k (C j)) (·.1.outer (C j))
  have e0 : 0 ≤ a + b.error k.length w l / p ^ k.length := by unfold Band.error; positivity
  have each j x : U j x ∈ F.base ∧ F.HasDeepNormOnLayer (fun i => F.N i ^ k.length • global k (F.H i)) D (U j x) (a + b.error k.length w l / p ^ k.length) := by
    have mem := inf_mem mW (fits.inner (mC j))
    obtain _ | ⟨x, m⟩ := x
    · obtain ⟨y, y0, near⟩ := first j has fits small mem (by simp)
      refine ⟨mem, (congrArg (F.HasDeepNormOnLayer · D _ _) (funext fun i => ?_)).mp (((bound j).add ⟨y, y0, Family.smul near (-1)⟩ small mem).mono (by simp))⟩
      dsimp only [Pi.add_apply, Pi.smul_apply]; module
    exact ⟨fits.outer (mC j) m, (second j x m has fits small (fits.outer (mC j) m) (by simp)).mono (by linarith)⟩
  refine Boundary.on_of_cover small e0 (by positivity) mW mM M0 ((crude has fits).mono fun _ h _ _ thick => h thick fun _ => False.elim) fun ε ε0 => ?_
  obtain ⟨s, cover⟩ := cover ε ε0
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (s × Option {x | x ∈ k})
  refine ⟨m, 1, fun n => if l : n < m then U (e.symm ⟨n, l⟩).1 (e.symm ⟨n, l⟩).2 else 0, fun n => ?_, fun q => ?_⟩
  · dsimp only; split_ifs; exacts [each .., ⟨zero_mem _, Family.on_zero.mono e0⟩]
  rw [one_smul, Pi.add_apply, Finset.sum_apply]
  obtain le | lt := le_or_gt (W q) (ε * M q)
  · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => le_sup_right) le
  have rest := mul_nonneg ε0.le (M0 q); have pos := rest.trans_lt lt
  obtain ⟨j, i, le⟩ := cover q lt
  obtain ⟨x, le⟩ : ∃ x, W q ≤ U j x q := by
    have low := le.trans ((holds j).2 (pos.trans_le le)).1; have e := b.z_eq q
    by_cases! l : ∀ x ∈ k, x.υ q ≤ 2 * b.z q
    · exact ⟨none, le_min le_rfl (le_min le (by have := (top_le k).2 ⟨by linarith, l⟩; dsimp; clear * - this e low pos; grind))⟩
    obtain ⟨x, m, l⟩ := l
    exact ⟨some ⟨x, m⟩, le_min (le_min le (by dsimp; linarith)) (strict q pos x m)⟩
  exact le_add_of_le_of_nonneg (le_trans (le_sup_of_le_left (by simpa)) (Finset.single_le_sum (fun _ _ => le_sup_right) (Finset.mem_range.2 (e (⟨j, i⟩, x)).2))) rest

end FormsAsCovers.Summit.Far.Scales
