import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.NearNullDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.CuspFormRecurrence

noncomputable section
namespace FormsAsCovers.Summit.Far.Prime
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp Fibres Filter NumberField
open FormsAsCovers.Tests.Hecke (Good)
open Grand (HasField Fld frank Exponent)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Summit.Hecke (dead IsProduct isTest_congr)
open scoped Matrix.Norms.Operator

open Polynomial in
theorem exists_tempered {k : ℕ} {α : Fin k → ℂ} (le : ∀ i, ‖α i‖ ≤ 1) : ∃ g, IsTempered g ∧ ∏ i, (X - C (α i)) ∣ g.map Complex.ofRealHom := by
  have eq (z : ℂ) : (X ^ 2 - C (2 * z.re) * X + C z.normSq).map Complex.ofRealHom = (X - C z) * (X - C (starRingEnd ℂ z)) := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Complex.ofRealHom_eq_coe]
    rw [← Complex.add_conj, ← Complex.mul_conj, C_add, C_mul]; ring
  refine ⟨∏ i, (X ^ 2 - C (2 * (α i).re) * X + C (α i).normSq), ?_⟩
  simp only [IsTempered, Polynomial.map_prod, eq, Finset.prod_mul_distrib]
  refine ⟨⟨Finset.univ.1.map α + Finset.univ.1.map (starRingEnd ℂ <| α ·), by simp [or_imp, forall_and, le], ?_⟩, dvd_mul_right ..⟩
  simp only [FormsAsCovers.Bound.withRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_map]; rfl

variable {P : Type} [Divisors P] {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {pr : P → Pair n} {Z : P → ℝ}

variable (d) in
theorem exists_norm (h : IsSpecial Z N pr) (σ) : ∃ H, IsConvex H ∧ ∃ (e q : ℕ) (E : ℝ), ∀ ⦃f : Lattices n N → ℝ⦄ ⦃A⦄, IsShort f σ → Cusp.Bound f e A → ∀ᶠ T in theories P d,
    ∀ R ≥ (1 : ℝ), R • T.H - H ∈ T.Nef → ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) (E * R ^ q * A * a) (test pr T f Z χ) := by
  obtain ⟨⟨_, m, b⟩, _, adm⟩ := And.intro h.charts.net_bounded (h.fibre.admits h.charts σ)
  obtain ⟨H, c, rfl⟩ := b.convex
  obtain ⟨q, E, le⟩ := h.charts.net.exists_bound b (Infinity.True.Finite.const d 0)
  obtain ⟨e, B, decays⟩ := exists_decays h.charts q
  refine ⟨H, c, e, q, E * 2 ^ q * B, fun f A w bound => ?_⟩
  have r := w.rapid h.charts
  filter_upwards [h.node.exists_inner ((h.inner_test r.1 r.2).and (eventually_inner_of_rich (le adm h.fibre.convexOn r.1 r.2 (decays _ _ bound)))) c] with T k R one nef a χ t
  obtain ⟨I, rfl, nef, eq, le⟩ := k R (by positivity) nef
  exact I.isTest_iff.1 (Eq.subst (funext (eq t)).symm ((le I.const _ a _ (by linarith) nef (I.isTest_iff.2 t)).2.of_le (le_of_eq (by ring))))

variable [IsGauss (Fld n)]

set_option backward.isDefEq.respectTransparency false in
theorem IsWord.isProduct {w : List ((P → Pair n) × (Lattices n N → ℝ))} (h : IsWord Z w) (div : Z ∈ (convex P).Div) (G : Good n N) (X : Summit.Model P d) :
    IsProduct X Z (word Z w) := by
  classical
  induction w with
  | nil => exact Summit.Hecke.isProduct_id div
  | cons x l old =>
  obtain ⟨pr, f⟩ := x
  obtain ⟨⟨s : IsSpecial Z N pr, σ, w : IsShort f σ⟩, h⟩ := List.forall_mem_cons.1 h
  obtain ⟨ι, _, Ψ, good, near⟩ := old h
  have pos (m : ℕ) : 0 < 1 / (m + 1 : ℝ) := by positivity
  have small m := hecke_zero G.not_mem (w.1.trim (pos m).le) ▸ Summit.Hecke.isSmall_trim G w (pos m) 0
  have v (m : ℕ) : IsShort (trim f (1 / (m + 1))) σ := ⟨(small m).1, fun o => by simpa using (small m).2 o⟩
  have rest (m : ℕ) : IsShort (f - trim f (1 / (m + 1))) σ := ⟨⟨fun g => (w.1.lipschitz g).comp (LocallyLipschitz.id.sub (LocallyLipschitz.id.sub
    ((LocallyLipschitz.id.const_min _).const_max _))), fun d => ⟨_, (w.1.bound (d * 2)).choose_spec.sub_trim (pos m)⟩⟩, fun o => w.2 fun z => o (by simp [trim, z, (pos m).le, -one_div])⟩
  obtain ⟨K, fine, _⟩ := Summit.Hecke.exists_fine (N := N) s.fibre.1 (.of_forall fun _ => trivial)
  refine ⟨ℕ × ι, inferInstance, fun x T χ => test pr T (trim f (1 / (x.1 + 1))) Z (Ψ x.2 T χ), fun x => ⟨.comp (Summit.Hecke.isClass_of_lift s.1 rfl
    (fine.piecewise s.fibre (small x.1)) (Summit.Hecke.mem_lifts.2 (s.inner_charts K (v x.1)))) (good x.2).1 (good x.2).2,
      (s.isLocal (v x.1)).comp (good x.2).2 s.1.div⟩, ?_⟩
  obtain ⟨H₀, cv, e, q, E, norm⟩ := exists_norm d s σ
  obtain ⟨⟨A, bound⟩, C, b⟩ := And.intro (w.1.bound e) (w.1.bound (e * 2))
  filter_upwards [near, polars_mem (Space.mem_div cv), Summit.Hecke.polars_true X ((norm w bound).and (s.isLocal w).linear), eventually_countable_forall.2 fun m =>
    Summit.Hecke.polars_true X ((s.linear w (v m) 1 (-1)).and (norm (rest m) (b.sub_trim (pos m))))] with H ⟨⟨a, t⟩, near⟩ mem one two
  obtain ⟨R, R1, dom⟩ := ((eventually_ge_atTop 1).and ((Transport.IsAmple.polar (A := X.self.all.rich H)).eventually ⟨H₀, mem⟩)).exists
  have nef (Y : X.Over) : R • (theory H Y).H - H₀ ∈ (theory H Y).Nef := ⟨_, dom.2, rfl⟩
  refine ⟨⟨_, fun Y => (one Y).1 R R1 (nef Y) (t Y)⟩, fun ε p => ?_⟩
  have lim : Continuous fun x : ℝ => E * R ^ q * A * x + E * R ^ q * √(C * x) * (a + |(-1 : ℝ)| * x) := by fun_prop
  obtain ⟨m, le⟩ := (((lim.tendsto' 0 0 (by simp)).comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually_le_const p).exists
  obtain ⟨i, near⟩ := near _ (pos m)
  refine ⟨(m, i), fun Y => ?_⟩
  have k := isTest_congr (s := Ψ i _ Period.Local.euler) ((t Y).add ((near Y).smul (-1))) (by simp)
  refine isTest_congr ((((one Y).1 R R1 (nef Y) (near Y)).add ((two m Y).2 R R1 (nef Y) k)).of_le le) fun M on => ?_
  have x := (one Y).2 (t Y) k 1 (-1) M on; have y := (two m Y).1 k M on
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at x y
  exact .trans (by dsimp only [Pi.sub_apply, word, List.foldr_cons]; ring) (congrArg₂ (· + ·) x y).symm

variable {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {ρ : ℝ → ℝ} {g : Polynomial ℝ}

theorem exists_recurs (fam : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) (G : Good n N) (tame : IsTame N φ) (satake : RamanujanBound.Statement.HasSatake G.v φ α)
    (cut : IsCutoff 0 ρ) (dvd : ∏ i, (.X - .C (α i)) ∣ g.map Complex.ofRealHom) {υ : P → ℝ} (unit : υ ∈ units P) (o : ℕ) {A : Set ℝ} (count : A.Countable) :
    ∃ B₀, Exact.IsBase o (fun p => (pr p).det) υ B₀ ∧ ∃ S : Set (Exponent (Graph.base n)), S.Countable ∧ ∀ {d} [NeZero d] {X : Summit.Model P d} {B L},
      Summit.Hecke.Ready X B (fun p => (pr p).det) υ (fun p => (pr p).det.z) L S (Summit.Hecke.equation G).exponentFieldMirror → B₀ ∈ Deg B → ∀ s ∈ A,
        SatisfiesHeckeRecurrence₂ (special pr G.v) (dead X B (special pr G.v) (υ :: L)) N φ ρ pr g (Real.log G.v.asIdeal.absNorm) s := by
  obtain ⟨B₀, base, S, few, main⟩ := Summit.Hecke.exists_recurs G fam rank tame unit o (count.image (-·))
  refine ⟨B₀, base, S, few, fun {d _ X B L} ready mem s m j w is => ?_⟩
  have c := cut.cutoffAt (n := n) s
  have : Summit.Hecke.after (word (special pr G.v) w) (∑ e ∈ g.support, _) ∈ _ := main ready mem (-s) ⟨s, m, rfl⟩ (g := g)
    (f := fun j => weightOf N φ (cutoffAt n ρ (s + j * Real.log G.v.asIdeal.absNorm)))
    ⟨(frank n - 1) / 2, fun u => cutoffAt n ρ s (-u), α, satake, Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp (c.1.comp LocallyLipschitz.id.neg),
      fun u o => by simpa [Real.dist_eq, ← neg_add', -neg_add_rev] using c.2 (Complex.ofReal_ne_zero.1 o),
      fun j => congrArg (weight N φ) (funext fun u => by simp only [cutoffAt]; push_cast; ring_nf), by simpa⟩ (is.isProduct (isNode_special fam G.v).div G X) j
  simpa only [map_sum, map_smul, Int.cast_add, Int.cast_natCast] using! this

end FormsAsCovers.Summit.Far.Prime
