import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.FirstOrderApproximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Orbits.TranslationBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Filter Matrix IsUltrametricDist
open ProPGrothendieck.SurfaceGroupOuterActions.C (norm_rep_prod_pow_sub_first_order_le eventually_mul_inv_pow_lt norm_mul_le_of_le_of_mul_le ultrametric_norm_add_le_of_le₉ norm_prime_padicComplex₁₂)
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
def continuousDegreeBelow (c : ℕ) : Submodule ℂ_[p] C(X.Q, ℂ_[p]) := (evP ⊤ c).comap (ContinuousMap.coeFnLinearMap ℂ_[p])
def continuousDegreeBelowRep (c : ℕ) : X.E →* (continuousDegreeBelow X c →L[ℂ_[p]] continuousDegreeBelow X c) where
  toFun e := LinearMap.mkContinuous ⟨⟨fun f => ⟨f.1.comp ⟨X.κ e⁻¹, continuous_action_map₂ _⟩, degreeBelow_top_comp_action f.2 _⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun f => by
    rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun q => f.1.norm_coe_le_norm _
  map_one' := by ext f q; simp
  map_mul' a b := by ext f q; simp
variable {X}
theorem continuousDegreeBelowRep_apply₂ {c e} (f : continuousDegreeBelow X c) (q) : (continuousDegreeBelowRep X c e f).1 q = f.1 (X.κ e⁻¹ q) := rfl
theorem norm_prod_action_sub_linear_le (c) {j : ℕ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (g : Fin j → X.G) (a : ∀ i, p * ‖continuousDegreeBelowRep X c (g i) - 1‖ ≤ r) (t t' : Fin j → ℕ) (w : continuousDegreeBelow X c) (q) :
    ‖w.1 (X.κ (((List.finRange j).map fun i => g i ^ t i).prod⁻¹ : X.G) q) - w.1 (X.κ (((List.finRange j).map fun i => g i ^ t' i).prod⁻¹ : X.G) q) -
      ∑ i, ((t i : ℂ_[p]) - t' i) * (w.1 (X.κ ((g i)⁻¹ : X.G) q) - w.1 q)‖ ≤ ‖fun i => (t i : ℂ_[p]) - t' i‖ * r ^ 2 * ‖w‖ := by
  have b := norm_rep_prod_pow_sub_first_order_le ((continuousDegreeBelowRep X c).comp X.G.subtype) r0 r1 g a t t' w
  rw [← Submodule.norm_coe] at b
  refine le_of_eq_of_le (congrArg _ ?_) ((ContinuousMap.norm_coe_le_norm _ q).trans b)
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  rfl
theorem finiteDimensional_continuousDegreeBelow₂ (an : LogarithmConvergenceBounds₂) (c) : FiniteDimensional ℂ_[p] (continuousDegreeBelow X c) := by
  obtain ⟨d, ρ, φ, t, -, a, -⟩ := ((an p X).2 ⊤ c (by simp)).2.2
  let g : Fin d → C(X.Q, ℂ_[p]) := fun i => ⟨fun q => φ i q • 1, (t.2 i).1.smul continuous_const⟩
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range g)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ_[p] (Set.range g)) fun f h => ?_
  obtain ⟨x, e⟩ := a _ h
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, ContinuousMap.ext fun q => .trans ?_ (congrFun e q).symm⟩
  simp [g, cb]
theorem norm_continuousDegreeBelowRep_pow_sub_one_le₂ (an : LogarithmConvergenceBounds₂) (c) (e : X.E) : ∃ B ≥ 0, ∀ᶠ k in atTop, ‖continuousDegreeBelowRep X c (e ^ p ^ k)⁻¹ - 1‖ ≤ B * (p : ℝ)⁻¹ ^ k := by
  have := finiteDimensional_continuousDegreeBelow₂ (X := X) an c
  let b := Module.finBasis ℂ_[p] (continuousDegreeBelow X c)
  obtain ⟨C, C0, hC⟩ := b.exists_opNorm_le (F := continuousDegreeBelow X c)
  choose B B0 hB using fun i => (difference_quotient_uniform_and_norm_le an (by simp) (b i).2 e).2.2
  have s : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => B0 i
  refine ⟨C * ∑ i, B i, by positivity, (eventually_all.2 hB).mono fun k h => ?_⟩
  rw [mul_assoc]
  refine hC (by positivity) fun i => (ContinuousMap.norm_le _ (by positivity)).2 fun q => le_trans (le_of_eq ?_) ((h i q).trans ?_)
  · simp [continuousDegreeBelowRep_apply₂]
  · gcongr; exact Finset.single_le_sum (fun i _ => B0 i) (Finset.mem_univ i)
theorem norm_difference_sub_vecMul_log_action_le (an : LogarithmConvergenceBounds₂) {c j} (u : Fin j → X.G) (f : Fin j → X.F) (h : ∀ i, IsKilledByIteratedDifferences ⊤ c (f i)) {η : ℝ} (n : 0 < η) : ∃ (k : ℕ) (v : (Fin j → ℕ) → X.G), ∀ t t' q i,
    ‖((p : ℂ_[p]) ^ k)⁻¹ * (f i (X.κ (v t) q) - f i (X.κ (v t') q)) - ((fun a => (t a : ℂ_[p]) - t' a) ᵥ* of fun a i => ActionLogarithm₂ (u a).1 (f i) q) i‖ ≤
      ‖fun a => (t a : ℂ_[p]) - t' a‖ * η := by
  choose B B0 hB using fun a => norm_continuousDegreeBelowRep_pow_sub_one_le₂ an c (u a).1
  let F : Fin j → continuousDegreeBelow X c := fun i => ⟨⟨f i, (h i).1⟩, h i⟩
  have s : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => B0 i
  obtain ⟨k, k1, k2, k3, k4⟩ := ((eventually_all.2 hB).and ((eventually_all.2 fun x : Fin j × Fin j => (difference_quotient_uniform_and_norm_le an (by simp) (h x.2) (u x.1).1).2.1 η n).and
    ((eventually_mul_inv_pow_lt (p := p) (p * ∑ i, B i) one_pos).and (eventually_mul_inv_pow_lt (p := p) ((p * ∑ i, B i) ^ 2 * ‖F‖) n)))).exists
  refine ⟨k, fun t => ((List.finRange j).map fun a => (u a ^ p ^ k)⁻¹ ^ t a).prod⁻¹, fun t t' q i => ?_⟩
  have b := (norm_prod_action_sub_linear_le c (by positivity) k3.le (fun a => (u a ^ p ^ k)⁻¹) (fun a => by
    rw [mul_assoc]; gcongr; exact (k1 a).trans (by gcongr; exact Finset.single_le_sum (fun i _ => B0 i) (Finset.mem_univ a))) t t' (F i) q).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm F i) (by positivity))
  simp only [inv_inv, Subgroup.coe_pow, show ∀ q, (F i).1 q = f i q from fun _ => rfl] at b
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ k := pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) _
  have d := norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ) (mul_nonneg (norm_nonneg _) n.le) fun a _ =>
    norm_mul_le_of_le_of_mul_le (norm_le_pi_norm (fun a => (t a : ℂ_[p]) - t' a) a) (k2 (a, i) q) le_rfl
  refine le_of_eq_of_le (congrArg _ ?_) (ultrametric_norm_add_le_of_le₉ (norm_mul_le_of_le_of_mul_le (x := ((p : ℂ_[p]) ^ k)⁻¹) le_rfl b ?_) d)
  · simp only [vecMul, dotProduct, of_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm _ ((p : ℂ_[p]) ^ k)⁻¹]
    ring
  · rw [norm_inv, norm_pow, norm_prime_padicComplex₁₂, mul_assoc, mul_left_comm]
    gcongr
    refine le_of_eq_of_le ?_ k4.le
    field_simp
end ProPGrothendieck.SurfaceGroupOuterActions.K
