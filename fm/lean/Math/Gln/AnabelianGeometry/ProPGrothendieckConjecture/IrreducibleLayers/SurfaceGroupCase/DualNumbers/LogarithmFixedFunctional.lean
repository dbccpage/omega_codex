import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.OrbitIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ClassTwoFunctions

noncomputable section
namespace ProPGrothendieck.IR
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.SurfaceGroupOuterActions (Fr ActionLogarithm an_holds₂ cb)
variable {p : ℕ} [Fact p.Prime]
section
variable {W E : Type} [NormedAddCommGroup W] [NormedSpace ℂ_[p] W] [FiniteDimensional ℂ_[p] W] [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
theorem tendsto_zero_of_pointwise_tendsto_zero (u : ℕ → W →L[ℂ_[p]] E) (h : ∀ w, Tendsto (u · w) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  let b := Module.finBasis ℂ_[p] W
  obtain ⟨C, C0, hC⟩ := b.exists_opNorm_le (F := E)
  refine squeeze_zero_norm (a := fun k => C * ∑ i, ‖u k (b i)‖) (fun k => hC (by positivity) fun i => Finset.single_le_sum (f := fun i => ‖u k (b i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) ?_
  simpa using (tendsto_finsetSum Finset.univ fun i _ => (h (b i)).norm).const_mul C
theorem functional_fixed_by_pow_of_log_tendsto_zero (T : W →L[ℂ_[p]] W) (φ : W →L[ℂ_[p]] ℂ_[p]) (h1 : ∀ w, Tendsto (fun k => (T ^ p ^ k) w - w) atTop (𝓝 0))
    (h2 : ∀ w, Tendsto (fun k => ((p : ℂ_[p]) ^ k)⁻¹ * (φ ((T ^ p ^ k) w) - φ w)) atTop (𝓝 0)) : ∃ k, ∀ w, φ ((T ^ p ^ k) w) = φ w := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let d := fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • φ.comp (T ^ p ^ k - 1)
  have a := (tendsto_zero_of_pointwise_tendsto_zero d fun w => by simpa [d] using h2 w).norm
  have b : Tendsto (fun k => T ^ p ^ k) atTop (𝓝 1) := tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_pointwise_tendsto_zero _ h1)
  let R := fun k : ℕ => 1 - (p : ℂ_[p])⁻¹ • ∑ i ∈ Finset.range p, (T ^ p ^ k) ^ i
  have c : Tendsto (fun k => ‖R k‖) atTop (𝓝 0) := by
    have := (((tendsto_finsetSum (Finset.range p) fun i _ => b.pow i).const_smul (p : ℂ_[p])⁻¹).const_sub 1).norm
    simp only [one_pow, Finset.sum_const, Finset.card_range] at this
    rwa [← Nat.cast_smul_eq_nsmul ℂ_[p], inv_smul_smul₀ p0, sub_self, norm_zero] at this
  obtain ⟨K, hK⟩ := eventually_atTop.1 (c.eventually_le_const one_half_pos)
  have e : ∀ k, K ≤ k → ‖d k‖ ≤ ‖d (k + 1)‖ := fun k o => by
    have : ‖d k‖ ≤ max ‖d (k + 1)‖ (‖d k‖ / 2) := ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun w => by
      have : d k w = d (k + 1) w + d k (R k w) := by
        simp only [d, R]
        rw [pow_succ p k, pow_mul, ← mul_geom_sum (T ^ p ^ k)]
        generalize ∑ i ∈ Finset.range p, (T ^ p ^ k) ^ i = S
        generalize T ^ p ^ k = S'
        simp [pow_succ]
        ring
      rw [this, max_mul_of_nonneg _ _ (norm_nonneg _)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ((d _).le_opNorm w) (((d k).le_opNorm_of_le ((R k).le_of_opNorm_le (hK k o) w)).trans_eq (by ring)))
    exact (le_max_iff.1 this).elim id fun h => by linarith [norm_nonneg (d (k + 1)), norm_nonneg (d k)]
  have f : d K = 0 := norm_le_zero_iff.1 (by simpa using ge_of_tendsto a (eventually_atTop.2 ⟨K, Nat.le_induction le_rfl fun k o i => i.trans (e k o)⟩))
  exact ⟨K, fun w => by simpa [d, p0, sub_eq_zero] using ContinuousLinearMap.ext_iff.1 f w⟩
end
theorem fixed_by_prime_power_of_log_eq_zero {X : Fr p} {N : Subgroup X.Q} (s : IsOpenActionStableSubgroup N) (e : X.E) (y : X.Q) : ∃ k, ∀ f : X.F, SurfaceGroupOuterActions.IsKilledByAugmentationPower N 3 f → (∀ j : ℕ, ActionLogarithm e (f ∘ X.κ (e ^ j)) y = 0) → f (X.κ (e ^ p ^ k) y) = f y := by
  have pl : ∀ (f : X.F) u, SurfaceGroupOuterActions.IsKilledByAugmentationPower N 3 f → SurfaceGroupOuterActions.IsKilledByAugmentationPower N 3 (f ∘ X.κ u) := fun f u h => ⟨h.1.comp (continuous_kappa_apply₅ _), fun l a v => by
    rw [iteratedDifference_comp_mulAut, h.2 _ (by simpa using a) (List.forall_mem_map.2 fun x m => s.2 _ x (v x m))]; rfl⟩
  let W : Submodule ℂ_[p] C(X.Q, ℂ_[p]) := (SurfaceGroupOuterActions.evP N 3).comap (ContinuousMap.coeFnLinearMap ℂ_[p]) ⊓
    { carrier := {f | ∀ j : ℕ, Tendsto (fun k => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ j) (X.κ (e ^ p ^ k) y)) - f (X.κ (e ^ j) y))) atTop (𝓝 0)}
      zero_mem' := fun j => by simp
      add_mem' := fun a b j => by simpa [← mul_add, add_sub_add_comm] using (a j).add (b j)
      smul_mem' := fun c _ a j => by simpa [← mul_sub, mul_left_comm c] using (a j).const_mul c }
  have : FiniteDimensional ℂ_[p] W := by
    obtain ⟨d, ρ, φ, t, -, a, -⟩ := ((an_holds₂ p X).2 N 3 s.1).2.2
    let g : Fin d → C(X.Q, ℂ_[p]) := fun i => ⟨fun q => φ i q • 1, (t.2 i).1.smul continuous_const⟩
    have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range g)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ_[p] (Set.range g)) fun f h => ?_
    obtain ⟨x, e⟩ := a _ h.1
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, ContinuousMap.ext fun q => .trans ?_ (congrFun e q).symm⟩
    simp [g, cb]
  let T : W →L[ℂ_[p]] W := LinearMap.toContinuousLinearMap ⟨⟨fun f => ⟨f.1.comp ⟨X.κ e, continuous_kappa_apply₅ _⟩, pl _ e f.2.1, fun j => by simpa [pow_succ'] using f.2.2 (j + 1)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have t : ∀ (n : ℕ) (f : W) q, ((T ^ n) f).1 q = f.1 (X.κ (e ^ n) q) := fun n => by
    induction n with
    | zero => simp
    | succ n i => exact fun f q => by rw [pow_succ, pow_succ', map_mul]; exact i (T f) q
  obtain ⟨k, hk⟩ := functional_fixed_by_pow_of_log_tendsto_zero T ((ContinuousMap.evalCLM ℂ_[p] y).comp W.subtypeL) (fun w => by
    obtain ⟨B, B0, h⟩ := (action_pow_pow_sub_norm_bound an_holds₂ s.1 w.2.1 e).2.2
    refine NormedAddGroup.tendsto_nhds_zero.2 fun η n => (h.and (eventually_mul_inv_pow_lt (p := p) B n)).mono fun k a => lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun q => ?_) a.2
    exact le_of_eq_of_le (congrArg (‖· - _‖) (t _ w q)) (a.1 q)) fun w => (w.2.2 0).congr fun k => by rw [pow_zero, map_one]; exact congrArg (fun s => _ * (s - _)) (t _ w y).symm
  refine ⟨k, fun f a b => (t _ _ _).symm.trans (hk ⟨⟨f, a.1⟩, a, fun j => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η n => ?_⟩)⟩
  exact ((action_pow_pow_sub_norm_bound an_holds₂ s.1 (pl f (e ^ j) a) e).2.1 η n).mono fun k c => by have := c y; rw [b j] at this; simpa using this
end ProPGrothendieck.IR
