import Mathlib
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.CoefficientLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing

theorem mem_smul_top_of_ent {B : Type} [CommRing B] {n : ℕ} (I : Ideal B)
    (M : Matrix (Fin n) (Fin n) B) (h : ∀ i j, M i j ∈ I) :
    M ∈ I • (⊤ : Submodule B (Matrix (Fin n) (Fin n) B)) := by
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : B) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem_smul (h i j) Submodule.mem_top

theorem ent_of_mem_smul {A : Type} [CommRing A] {n : ℕ} {I : Ideal A} {N : Submodule A (Matrix (Fin n) (Fin n) A)}
    {M : Matrix (Fin n) (Fin n) A} (h : M ∈ I • N) (i j : Fin n) : M i j ∈ I := by
  refine Submodule.smul_induction_on h (fun r hr x _ => ?_) (fun x y hx hy => ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  · rw [Matrix.add_apply]
    exact I.add_mem hx hy

theorem isCont_lift {p : ℕ} [Fact p.Prime] {G : Type} [TopologicalSpace G] {B : Type} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] {β : B} (hβ : β ∈ maximalIdeal B) {n : ℕ}
    {y : G → Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p))}
    (hy : ArtinSoluble.IsCont (PowerSeries (ZMod p)) y) :
    ArtinSoluble.IsCont B (fun g => (y g).map (fun F => evAt β hβ (liftPowerSeriesCoeffwise F))) := by
  obtain ⟨N, -, -, hc⟩ := hy
  refine ⟨⊤, Module.Finite.fg_top, fun t => Submodule.mem_top, fun m t => ?_⟩
  filter_upwards [hc m t] with s hs
  refine mem_smul_top_of_ent _ _ fun i j => ?_
  have h1 := ent_of_mem_smul hs i j
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h1
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← map_sub]
  have h2 := evAt_mem_pow hβ (liftPowerSeriesCoeffwise (y s i j) - liftPowerSeriesCoeffwise (y t i j) : PowerSeries B) m fun k hk => by
    have e := h1 k hk
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at e
    rw [map_sub, coeff_coeffLift, coeff_coeffLift, e, sub_self]
  exact Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.pow_mem_pow hβ m)) h2

end ArtinAllFieldsProofs.CoefficientLiftEvaluation
