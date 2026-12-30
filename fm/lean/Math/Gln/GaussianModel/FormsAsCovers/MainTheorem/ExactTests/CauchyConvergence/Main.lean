import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.CauchyConvergence.SlopeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.BandAtInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.SmallWallWeight

noncomputable section
namespace FormsAsCovers.Summit.Exact

namespace EventuallyAnglesNear
open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open FormsAsCovers.Infinity.True.Single
open Polar (move)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X)
variable {P : Type} [Divisors P] {m q N : ℕ} {F : Setup (whole P)} {Z : (whole P).Convex} {τ V W D : P → ℝ} {π : Patches P} {K ε : ℝ} {ζ : ℕ → Tests.Poly P}
  {Good : Norm.Term F (m + 1) → Prop} (sound : Sound q F Z τ V W D π K) (built : IsBuilt Good Z W D π ζ)
include sound built

theorem exists_deep (pε : 0 < ε) : ∃ I, ∀ᶠ j in atTop, ∀ᶠ L : ℕ in atTop, ∀ᶠ T in F.theories, Near.NormOn T (T.LiesOn (W - (L : ℝ) • F.z)) (ζ j - π.upto D I) ε := by
  obtain ⟨b, bound, sum⟩ : ∃ b : ℕ → ℝ, (∀ i, Bounded F (π.cycle D i) (b i)) ∧ Summable fun i => |π.c i| * b i :=
    ⟨_, sound.tidy.bounded_cycle, (sound.tidy.summable.mul_right (F.R * fee F)).congr fun _ => by ring⟩
  obtain ⟨J, tail⟩ := sum.vanishing (Iic_mem_nhds pε)
  obtain ⟨I, big⟩ := J.exists_nat_subset_range
  refine ⟨I, (eventually_ge_atTop I).mono fun j late => ?_⟩
  obtain ⟨l, le, ξ, -, e, -, null, -⟩ := built.choose_spec.2 j
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * l + 4 : ℝ)] with L deep
  filter_upwards [eventually_countable_forall.2 fun i => (bound i).norm, F.rich (Tests.Space.eventually_null (Ideal.mem_iInf.1 null
    ⟨W - (L : ℝ) • F.z, fun p q _ => (mul_le_mul_of_nonneg_right deep (F.nonneg p)).trans (sub_pos.1 q).le⟩) (sound.band.deep L))] with T norm null c χ t M on
  have := t.2; have := T.mass_nonneg M
  grw [e, add_sub_assoc, map_add, LinearMap.add_apply, Pi.add_apply, null (t.mono (by simp)) on, zero_add, Patches.upto, Patches.upto, ← sum_sdiff_eq_sub (range_mono (by omega))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, Finset.sum_apply]
  refine (norm_sum_le_of_le (E := ℝ) _ fun i _ => ((norm i Tests.Sheaves.thick_top t).smul (π.c i)).le trivial).trans ?_
  simp only [← mul_assoc]
  grw [← sum_mul, ← sum_mul, Set.mem_Iic.1 (tail _ (sdiff_disjoint.mono_right big))]

variable {r : P → P} {Det : P → ℂ → ℝ → Prop} {full : Prop} (leaf : Leaf F Z τ V W π N m r Det full) (computes : Computes m leaf.A τ V W D leaf.ω ζ) (polys : ∀ j, ζ j ∈ F.polys)
  (outside : ∀ U : Ultrafilter P, (∀ᶠ p in U, F.z p ≤ V p) ∨ D =ᶠ[F.near F.z U] 0)
include computes polys outside

theorem exists_points (pε : 0 < ε) : ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < W p) → ‖(long 0 F Z).cls (F.near F.z U) (ζ j - ζ i)‖ ≤ ε := by
  have quarter := div_pos pε four_pos
  obtain ⟨I, L, tail⟩ := (hasDecayingNorms_tail sound built quarter).exists
  obtain ⟨⟨g, eg, base, -⟩, δ, pδ, small⟩ := And.intro (sound.cutoff L) (exists_pos_mul_lt pε (2 * ((L + 2) ^ q * linearApproxConst m F)))
  refine (eventually_atTop.1 ((tail.2 0 _ quarter).and (computes L δ pδ))).imp fun J all i li j lj U fin pos => ?_
  obtain deep | top := U.em fun p => L * F.z p < W p
  · obtain ⟨k, -, -, level⟩ := exists_level (F := F) (W := W) (l := 0) ((pos.and fin.2.choose_spec).mono fun p h => ⟨by simpa using h.1, (sound.depth.2 p).trans h.2.le⟩)
    grw [← sub_sub_sub_cancel_right _ _ (π.upto D I), map_sub, norm_sub_le, (all i li).1 U k fin level deep, (all j lj).1 U k fin level deep, zero_div]; linarith
  grw [norm_long (sub_mem (polys j) (polys i)), map_sub]
  obtain off | on := (outside U).symm
  · rw [Steady.cls_built sound built off, Steady.cls_built sound built off, sub_self, norm_zero]; exact pε.le
  have value n le := (all n le).2 U fin (on.and (top.mono fun _ => not_lt.1))
  by_cases! e : ∃ c, ∃ x ∈ (leaf.A c).Ω, (leaf.A c).Converges U x
  swap
  · rw [(value i li).1 (⟨fin.1, e ·⟩), (value j lj).1 (⟨fin.1, e ·⟩), sub_self, norm_zero]; exact pε.le
  obtain ⟨c, x, mem, conv⟩ := e
  obtain ⟨⟨_, _, u, a, e⟩, _, _, v, b, e'⟩ := And.intro ((value j lj).2 c x mem conv) ((value i li).2 c x mem conv)
  obtain ⟨Λ, norm, -, eq⟩ := base.toSized.exists_linear conv mem fin.1 m
  have here : F.z * g.1 =ᶠ[F.near F.z U] D := eg ▸ sound.tidy.trim_eq (top.mono fun p h => (not_lt.1 h).trans (mul_le_mul_of_nonneg_right (by simp) (F.nonneg p)))
  rw [e g here, e' g here, eq u, eq v, ← Λ.map_sub]
  exact (norm _ _ ((b.sub a).congr (sub_sub_sub_cancel_left ..).symm le_rfl)).trans (by rw [linearApproxConst] at small; linarith)

theorem exists_norm {κ} (ice : ∀ j, ∃ l ≥ j, IsFrozen l V W D π (Freezes (m := m) leaf.A leaf.ω) (ζ j)) (one : 1 ≤ K) (pε : 0 < ε) :
    ∃ J, ∀ i ≥ J, ∀ j ≥ J, ∀ᶠ T in (long 0 F Z).theories, Exact.Fit κ T → IsLong F τ W D Empty.elim K T 1 → Near.NormOn T (fun _ => True) (ζ j - ζ i) ε := by
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (K * ((2 ^ F.C) ^ 2 * (K * 2) + slopeBoundConstant₂ F))
  obtain ⟨⟨A, slants⟩, B, points⟩ := And.intro (exists_slants (κ := κ) sound leaf ice pη) (exists_points sound built leaf computes polys outside pη)
  obtain ⟨I, deep⟩ := exists_deep sound built pη
  refine (eventually_atTop.1 (deep.and ((eventually_ge_atTop A).and (eventually_ge_atTop B)))).imp fun J all i li j lj => ?_
  obtain ⟨⟨x, x₁, x₂⟩, y, y₁, y₂⟩ := And.intro (all i li) (all j lj)
  obtain ⟨L, x, y⟩ := (x.and y).exists
  filter_upwards [theories_long ((x.and y).and ((slants i x₁ j y₁).and ((price_eventually_theory_constants_eq F).and (F.rich (sound.band.abs_le (C := F.C) (K := K)))))),
    normOn_of_based (F := long 0 F Z) (K := K) (u := Empty.elim) (polys_long (sub_mem (polys j) (polys i))) nofun sound.band.concave sound.band.dW sound.div.1 le_rfl pη
      fun U fin on => based_of_norm le_rfl (points i x₂ j y₂ U fin on)] with T ⟨⟨x, y⟩, slants, price, band⟩ top fit long
  refine normOn_of_one fun χ t M _ => ?_
  have := slopeBoundConstant_pos₂ F; have := T.mass_nonneg M
  refine (band long.rules 1 one_pos long.band _ (K * (2 * η)) (η * slopeBoundConstant₂ F) L (by positivity) (by positivity) (Tests.Sheaves.thick_top.additive_op t.1 _)
    (Eventually.mono (slants fit long.rules long.band) fun δ h M => (h χ M t).trans_eq (by rw [Slope.slopeBoundConstant, price.1, price.2, mul_assoc η]; rfl))
    (fun M a b => (top long.shallow 1 one_pos nofun t ⟨a, b, fun _ _ => id⟩).trans_eq (by simp)) (fun M on => ?_) M).trans (by gcongr; linarith)
  rw [← sub_sub_sub_cancel_right _ _ (π.upto D I), map_sub]
  have := T.mass_nonneg M
  exact (norm_sub_le_of_le (E := ℝ) (y t on) (x t on)).trans (by grw [← one]; linarith)

end EventuallyAnglesNear

open Filter FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (rename)
variable {P : Type} [Divisors P] {ζ : Class P} {V : P → ℝ} {H H' Z Z' : P × ℝ → ℝ} {κ : TheoryConstantsCost} {m : ℕ}

def Class.IsCauchy (ζ : Class P) (V : P → ℝ) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) (m : ℕ) : Prop :=
  ∀ ε > 0, ∃ J, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - (H + Z) ∘ σ ∈ T.Nef →
    ∀ i ≥ J, ∀ j ≥ J, NormOn T (fun _ => True) (rename (· ∘ σ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V i)) (ε * R ^ (m + 1))

theorem Class.IsCauchy.mono (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) (h : ζ.IsCauchy V H Z κ m) : ζ.IsCauchy V H' Z' κ m := fun ε p =>
  have sum : IsConvex (H' + Z' - (H + Z)) := (x.add y).congr fun _ => by dsimp; ring
  (h ε p).imp fun _ h Y _ σ s => ((h Y σ s).and (s.above sum y)).mono fun _ h fit R one u => h.1 fit R one (h.2.1 u)

theorem Class.IsCauchy.exists_settled {B R N ε : ℝ} (h : ζ.IsCauchy V H Z κ m) (exact : ζ.IsExact V H Z κ m B) (cZ : IsConvex Z) (one : 1 ≤ R) (big : 1 ≤ N) (pε : 0 < ε) :
    ∃ J, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T → R • T.H - H ∘ σ ∈ T.Nef → T.H - N • Z ∘ σ ∈ T.Nef → ∀ i ≥ J,
      NormOn T (fun _ => True) (rename (· ∘ σ) (ζ.line V i)) ((B * R ^ (m + 1) + ε) / N) ∧
        ∀ j ≥ J, NormOn T (fun _ => True) (rename (· ∘ σ) (ζ.line V j) - rename (· ∘ σ) (ζ.line V i)) (ε / N) := by
  refine (h (ε / N / (R + 1) ^ (m + 1)) (by positivity)).imp fun J h Y _ σ s => ?_
  filter_upwards [h Y σ s, exact Y σ s, eventually_nef (Y := whole Y) (s cZ)] with T h exact nef fit x y i late
  replace h := h fit (R + 1) (by linarith) (by convert add_mem (add_mem x y) (T.Nef.smul_mem (sub_nonneg.2 big) nef) using 1; ext; dsimp; ring) i late
  rw [div_mul_cancel₀ _ (by positivity)] at h
  obtain ⟨j, le, exact⟩ := ((eventually_ge_atTop J).and (exact fit R one x N big y)).exists
  replace exact : NormOn T (fun _ => True) (rename (· ∘ σ) (ζ.line V j)) (B * R ^ (m + 1) / N) := by rw [Class.line, ← Class.pull_poly, Class.pull_pull]; exact exact
  exact ⟨by simpa [add_div] using normOn_sub exact (h j le) zero_le_one, h⟩

theorem Stock.isCauchy {q N z W t l F Z τ Z' V' π r Det full} (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (leaf : Leaf (True.wider F) Z τ V' (W ∘ down) π N m r Det full)
    (computes : True.Computes m leaf.A τ V' (W ∘ down) (point (V ∘ down) coord) leaf.ω ((ζ.pull down).poly (point (V ∘ down) coord))) (wide : (2 : ℝ) • V ∘ down + (2 : ℝ) • F.z ≤ V')
    (frozen : ∀ j, ∃ l ≥ j, True.IsFrozen l V' (W ∘ down) (point (V ∘ down) coord) π (True.Freezes (m := m) leaf.A leaf.ω) ((ζ.pull down).poly (point (V ∘ down) coord) j)) :
    ζ.IsCauchy V (F.H ∘ Inert.of) (Z' ∘ Inert.of) κ (m + 1) := fun ε pε => by
  refine (EventuallyAnglesNear.exists_norm (κ := κ) h.sound h.built.choose_spec leaf computes h.mem (fun U => ?_) frozen κ.one_le pε).imp fun J norm Y _ σ s => ?_
  · exact (U.em fun x => F.z x ≤ -2 * V (down x)).symm.imp (·.mono fun x p => show F.z x ≤ _ by have := wide x; dsimp at this; linarith) fun off =>
      (True.near_of (F := F) (Submodule.smul_mem _ (-2) (pulls_down.div (div_of_concave h.frames.concave))) off).mono fun x (p : 0 < -2 * V (down x)) =>
        max_eq_right (min_le_of_right_le (show V (down x) ≤ 0 by linarith))
  filter_upwards [h.op_line s, fitted_iff.1 (h.frames.unit s (F.fits.and (F.rich (eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2 fun li =>
    eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 fun lj => eventually_inf_principal.1 (norm i li j lj)))))] with T eq all fit R one nef i li j lj c χ t M _
  obtain ⟨⟨fits, norm⟩, long⟩ := all fit R one nef
  have : _ ≤ ε * c * T.mass M := norm i li j lj ⟨fits.dim, by
      convert add_mem fits.nef (long.base ()).2 using 1
      change (F.R + 1) • (Weighted.push ⟨T, R, one⟩ σ).sheaves.H - (F.H + ((0 : ℕ) + 1 : ℝ) • Z.1) = _; module, fits.thick⟩
    (Push.fit_directImage _ fit) ⟨long.1, long.2, long.3, long.4, long.5, long.6, long.7, nofun⟩ (Push.isTest.2 t) trivial
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply] at this ⊢
  grw [eq j one M t, eq i one M t, ← mul_sub, abs_mul, this, abs_of_pos (by positivity)]; apply le_of_eq; ring

end FormsAsCovers.Summit.Exact
