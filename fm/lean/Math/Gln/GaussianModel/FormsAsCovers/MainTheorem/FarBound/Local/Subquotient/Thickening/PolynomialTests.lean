import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.DeepSheafPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.LatticeNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.SheavesOverInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.FullNorm

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars derive)
open MvPolynomial (rename)
open Diagonal (IsLarge)
open FormsAsCovers.Summit.Robustness.Hodge (thinOf)

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {b : Band P} {h q : (convex P).Convex} {X : Summit.Model P d} {ρ : P → P} {π : Tests.Poly P}

theorem exists_stencil (h : (convex P).Convex) (C π) : ∃ t : Deg h →₀ ℝ, ∀ χ : Deg h → ℝ, t.sum (fun a t => t * χ a) = derive h C π χ 0 := by
  simp only [Fibres.derive, AlgHom.comp_apply]
  generalize (MvPolynomial.aeval _ : _ →ₐ[ℝ] AddMonoidAlgebra ℝ (Deg h)) π = x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b =>
    obtain ⟨⟨s, a⟩, t, b⟩ := And.intro a b
    exact ⟨s + t, fun χ => by rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), a, b, map_add]; rfl⟩
  | single a t => exact ⟨.single a t, by simp [Fibres.translate]⟩

structure Computes (T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)) (π : Tests.Poly P) : Prop where
  plain : T.IsPlain
  γ : T.γ = (convex P).polar h
  ξ : T.ξ = fun t => Diagonal.LatticeTranslates.eqn X.self.all (t • (convex P).polar h)
  eq (χ : Deg h → ℝ) : T.t.sum (fun a t => t * χ a) = derive h (Cox.const d 0) π χ 0

theorem Computes.value {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)} (c : Computes T π) {R : Type} [Ring R] [BigLength R] (E : (X.self.all.axes h).Mod R) :
    Diagonal.PartialClassEmbedding.value T.t E = derive h (Cox.const d 0) π E.obj.chi 0 := c.eq _

theorem thick_on_majorant_of_along {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes h).Mod R} (k : Robustness.ExactTestTheory.IsAlong E) : IsThickOnMajorant E :=
  k.thickOn Exact.direction_nonneg

theorem exists_computes (large : IsLarge h.1) (bound : ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (X.self.all.axes h).Mod R⦄, IsThickOnMajorant E →
    |derive h (Cox.const d 0) π E.obj.chi 0| ≤ size ((convex P).polar h) E) : ∃ T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h), Computes T π := by
  obtain ⟨t, eq⟩ := exists_stencil h (Cox.const d 0) π
  have full : Diagonal.LatticeTranslates.IsFull X (0 : Deg h →₀ ℝ) (q := h) ⟨((convex P).polar h).2, 1, one_pos, IsConvex.zero.congr (by simp)⟩ :=
    ⟨(convex P).polar h, rfl, fun _ _ _ _ E _ => by simpa [Diagonal.PartialClassEmbedding.value] using size_nonneg _ E⟩
  refine ⟨{ full.test large with t := t, bound := fun E thick => ?_ }, full.plain large, rfl, rfl, eq⟩
  exact (congrArg abs (eq E.obj.chi)).trans_le ((bound (thick_on_majorant_of_along (Diagonal.LatticeTranslates.along_of_thick large thick))).trans_eq (size_polar E))

theorem derive_comp (pulls : Exact.Pulls ρ) (dom : h.1 ∘ ρ ∈ Deg q) (vars : ∀ u ∈ π.vars, u ∈ Deg h) (C) (χ : (P → ℝ) → ℝ) :
    derive h C π (χ <| ·.1 ∘ ρ) 0 = derive q C (rename (· ∘ ρ) π) (χ ·) 0 := by
  let f : Deg h →ₗ[ℝ] Deg q := (LinearMap.funLeft ℝ ℝ ρ).restrict fun _ ⟨c, x, y⟩ => Fibres.deg_le (H := ⟨_, pulls h.2⟩) dom ⟨c, pulls x, pulls y⟩
  exact congrFun (Fibres.derive_pull (π := f) (σ := ρ) (fun _ => rfl) C vars (χ ·)) 0

variable (h) in
def mean (pulls : Exact.Pulls ρ) : (convex P).Convex :=
  ⟨(2⁻¹ : ℝ) • h.1 + (2⁻¹ : ℝ) • h.1 ∘ ρ, Divisors.add_mem (Divisors.smul_mem (by simp) h.2) (Divisors.smul_mem (by simp) (pulls h.2))⟩

set_option maxHeartbeats 800000 in
theorem exists_tests_hasDeepNorm (k : List (LinePolynomialData d b)) {𝓖 : Filter (P → P)} (one : pure id ≤ 𝓖) (pulls : ∀ᶠ ρ in 𝓖, Exact.Pulls ρ ∧ b.Z ∘ ρ = b.Z) (settles : ∀ x ∈ k, x.HasPolynomialApproximation 𝓖) :
    ∃ M ≥ 1, ∀ ε > 0, ∃ π : ℕ → Tests.Poly P, ∃ B ≥ 1, ∃ S ∈ 𝓖, ∀ Λ ⊆ S, Λ.Countable → ∀ᶠ G in polars P, ∀ (X : Summit.Model P d) {I : Type} {l : Filter I} {h : I → (convex P).Convex} {N : I → ℝ},
      Tendsto N l atTop → (∀ i, IsLarge (h i).1 ∧ G.1 ∈ Deg (h i) ∧ B ≤ N i ∧ IsConvex ((h i).1 - (2 : ℝ) • b.U) ∧ IsConvex ((h i).1 - N i • b.Z)) →
      ∃ T : ∀ i, Diagonal.PartialClassEmbedding.Test (X.self.all.axes (h i)), (∀ i, Computes (T i) ((N i ^ k.length / M) • π ⌈N i⌉₊) ∧ Approximates k π M ε B id (h i)) ∧
        ∀ {J : Type} {𝒰 : Filter J} (f : J → I) (ρ : J → P → P) (p : ∀ j, Exact.Pulls (ρ j)), Tendsto f 𝒰 l → (∀ j, ρ j ∈ Λ) →
          ∃ D : ∀ j, Diagonal.PartialClassEmbedding.Test (X.self.all.axes (mean (h (f j)) (p j))), (∀ j, Diagonal.LatticeTranslates.Differs (T (f j)) (ρ j) 2 (D j)) ∧
            ∀ {κ : Type} (z : ∀ _, κ → _), Diagonal.HasDeepNorm X 𝒰 D z (ε / M) := by
  obtain ⟨M, M1, each⟩ := exists_approximates k (pulls.mono fun _ => And.left) settles
  refine ⟨M, M1, fun ε ε0 => ?_⟩
  obtain ⟨π, vars, B, B1, each⟩ := each ε ε0
  have M0 := one_pos.trans_le M1; have same n : rename (· ∘ id) (π n) = π n := MvPolynomial.rename_id_apply _
  refine ⟨π, B, B1, _, each.and pulls, fun Λ sub count => ?_⟩
  filter_upwards [polars_above (((eventually_countable_ball count).2 fun _ m => (sub m).1).and ((eventually_pure.1 (each.filter_mono one)).and
    (eventually_countable_forall.2 fun n => (π n).vars.eventually_all.2 fun _ m => Fibres.polars_mem (MvPolynomial.mem_supported.1 (vars n) m))))] with G all X I l h N lim fits
  choose large mem late wide long using fits
  have u i : IsConvex ((h i).1 - b.U) := ((wide i).add b.convex.1).congr fun _ => by dsimp; ring
  choose T computes using fun i => exists_computes (X := X) (h := h i) (π := (N i ^ k.length / M) • π ⌈N i⌉₊) (large i) fun R _ _ _ E thick => by
    have := ((all _ (mem i)).2.1 Robustness.ExactTestTheory.ample_polar (u i) (u i) _ (late i) (long i) thick).1
    rw [same] at this
    simpa [abs_div, abs_of_pos M0, div_mul_eq_mul_div, div_le_iff₀' M0] using this
  refine ⟨T, fun i => ⟨computes i, (all _ (mem i)).2.1⟩, fun {J 𝒰} f ρ p tends inside => ?_⟩
  have dom j : (h (f j)).1 ∈ Deg (mean (h (f j)) (p j)) ∧ (h (f j)).1 ∘ ρ j ∈ Deg (mean (h (f j)) (p j)) :=
    have x : IsConvex _ := (h (f j)).2; have y := p j x
    ⟨⟨2, ((x.add x).add y).congr fun _ => by dsimp [mean]; ring, y.congr fun _ => by dsimp [mean]; ring⟩,
      2, ((x.add y).add y).congr fun _ => by dsimp [mean]; ring, x.congr fun _ => by dsimp [mean]; ring⟩
  have half {v : P → ℝ} (c : IsConvex v) := c.const_mul (show (0 : ℝ) ≤ 2⁻¹ by simp)
  have both j {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (X.self.all.axes (mean (h (f j)) (p j))).Mod R} (thick : IsThickOnMajorant E) :
      letI t := derive (mean (h (f j)) (p j)) (Cox.const d 0) ((N (f j) ^ k.length / M / 2) • (rename (· ∘ ρ j) (π ⌈N (f j)⌉₊) - π ⌈N (f j)⌉₊)) E.obj.chi 0
      |t| ≤ size ((convex P).polar _) E ∧ ∀ θ ∈ Set.Icc (B / N (f j)) (1 / 2), |t| ≤ (ε * size ((convex P).polar _) E + B * thinOf ((convex P).polar _) θ E) / M := by
    have x : IsConvex ((mean (h (f j)) (p j)).1 - b.U) := (half ((wide (f j)).add (p j (h (f j)).2))).congr fun _ => by dsimp [mean]; ring
    have z : IsConvex ((mean (h (f j)) (p j)).1 - N (f j) • b.Z) := (half ((long (f j)).add (p j (long (f j))))).congr fun q => by
      dsimp [mean]; rw [show b.Z (ρ j q) = b.Z q from congrFun (sub (inside j)).2.2 q]; ring
    have each := all _ (Fibres.deg_le (dom j).1 (mem _))
    have old := each.2.1 Robustness.ExactTestTheory.ample_polar x x _ (late _) z thick
    have new := each.1 _ (inside j) Robustness.ExactTestTheory.ample_polar x (show IsConvex ((mean (h (f j)) (p j)).1 - _) from
      (half ((p j (wide (f j))).add (h (f j)).2)).congr fun _ => by dsimp [mean]; ring) _ (late _) z thick
    rw [same] at old
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_div, div_mul_eq_mul_div, mul_sub, abs_div, abs_of_pos (mul_pos M0 two_pos)]
    refine ⟨by grw [abs_sub, old.1, new.1]; exact le_of_eq (by field_simp; ring), fun θ m => ?_⟩
    have unit (ρ : P → P) : (drift ρ : ℝ) ≤ 1 := by unfold drift; split <;> simp
    have : 0 ≤ thinOf ((convex P).polar _) θ E := thin_nonneg ..
    grw [abs_sub_le _ (N (f j) ^ k.length * global k _ E.obj.chi), old.2 θ m, abs_sub_comm, new.2 θ m, unit, unit]; exact le_of_eq (by field_simp; ring)
  choose D gives using fun j => exists_computes (X := X) (h := mean (h (f j)) (p j)) (let ⟨c, c0, le⟩ := large (f j); ⟨2 * c, by positivity, fun q => (le q).trans (by
    dsimp [mean]; linarith [mul_nonneg c0.le ((large (f j)).nonneg (ρ j q))])⟩) fun R _ _ _ E thick => (both j thick).1
  refine ⟨D, fun j => ⟨rfl, ⟨(gives j).1, (gives j).2⟩, fun χ => ?_⟩, fun z 𝒱 le R _ _ _ Q deep η η0 => ?_⟩
  · have old := derive_comp Exact.Pulls.id (dom j).1 ((all _ (mem _)).2.2 ⌈N (f j)⌉₊) (Cox.const d 0) χ
    rw [same] at old
    rw [(gives j).eq (χ ·), (computes _).eq (χ <| ·.1 ∘ ρ j), (computes _).eq (χ ·)]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [derive_comp (p j) (dom j).2 ((all _ (mem _)).2.2 _), ← old]; simp only [Function.comp_id]; ring
  obtain ⟨θ, small, θ0, θ1⟩ := ((deep (η * M / B) (by positivity)).and (Ioo_mem_nhdsGT one_half_pos)).exists
  filter_upwards [small, le (((lim.comp tends).const_div_atTop B).eventually_le_const θ0)] with j ⟨has, thin⟩ late
  grw [(gives j).value, (both j (thick_on_majorant_of_along (Robustness.ExactTestTheory.Belongs.along (Z := ∅) (Robustness.ExactTestTheory.belongs_iff.2 ⟨has.1, nofun⟩)))).2 θ ⟨late, θ1.le⟩,
    show thinOf _ θ (Q j) ≤ _ from (le_add_of_nonneg_right (mul_nonneg θ0.le (size_nonneg ..))).trans thin]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Summit.Far.Scales
