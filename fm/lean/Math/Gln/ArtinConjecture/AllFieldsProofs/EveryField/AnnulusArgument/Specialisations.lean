import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.CoefficientLift
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open IsLocalRing

section Spec
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  {ϖ c : O}


variable {p : ℕ} [Fact p.Prime]

theorem fMap_liftedPowerSeries (hϖ : Irreducible ϖ) (hc0 : c ≠ 0) (hcm : c ∈ maximalIdeal O) {F : Type} [CommRing F]
    [Algebra (ZMod p) F] (ψ : O →+* F) (hψ : ∀ a ∈ maximalIdeal O, ψ a = 0) (G : PowerSeries (ZMod p)) :
    letI := isCompleteNoetherianLocal_annulusRing hϖ hc0
    ∀ hβ : bX ϖ c ∈ maximalIdeal (Ann ϖ c),
      fMap ϖ c ψ hψ hϖ (evAt (bX ϖ c) hβ (liftPowerSeriesCoeffwise G)) = PowerSeries.map (algebraMap (ZMod p) F) G := by
  letI := isCompleteNoetherianLocal_annulusRing hϖ hc0
  intro hβ
  ext m
  have e := evAt_trunc hβ (liftPowerSeriesCoeffwise (B := Ann ϖ c) G) (m + 1)
  rw [e, map_add, map_sum, map_mul, map_pow, fMap_annulusFirstGenerator ψ hψ hϖ hcm, PowerSeries.coeff_map]
  simp only [map_mul, map_pow, fMap_annulusFirstGenerator ψ hψ hϖ hcm, coeff_coeffLift, map_natCast]
  rw [map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero, map_sum]
  rw [Finset.sum_eq_single m (fun k _ hk => by
      rw [show ((((PowerSeries.coeff k G).val : ℕ) : PowerSeries F)) = PowerSeries.C (((PowerSeries.coeff k G).val : F))
        from (map_natCast PowerSeries.C _).symm, PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hk)])
    (by simp)]
  rw [show ((((PowerSeries.coeff m G).val : ℕ) : PowerSeries F)) = PowerSeries.C (((PowerSeries.coeff m G).val : F))
    from (map_natCast PowerSeries.C _).symm, PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
  rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_val, ZMod.cast_id', id]

theorem bMap_evAt (hϖ : Irreducible ϖ) (hc0 : c ≠ 0) (hcm : c ∈ maximalIdeal O) (H : PowerSeries (Ann ϖ c)) :
    letI := isCompleteNoetherianLocal_annulusRing hϖ hc0
    ∀ hβ : bX ϖ c ∈ maximalIdeal (Ann ϖ c),
      bMap ϖ c hϖ hcm (evAt (bX ϖ c) hβ H) = bMap ϖ c hϖ hcm (PowerSeries.constantCoeff H) := by
  letI := isCompleteNoetherianLocal_annulusRing hϖ hc0
  intro hβ
  rw [evAt_sub_const hβ H, map_add, map_mul, bMap_annulusFirstGenerator, zero_mul, add_zero]

end Spec

section Kill
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem map_kill (f : R →+* S) {e : R} (he : f e = 0) (N : Submodule R (Matrix (Fin (n + 1)) (Fin (n + 1)) R))
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M ∈ Ideal.span {e} • N) : M.map f = 0 := by
  refine Submodule.smul_induction_on hM (fun r hr m _ => ?_) (fun a b ha hb => ?_)
  · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    ext i k; simp [Matrix.smul_apply, he]
  · rw [show (a + b).map f = a.map f + b.map f from map_add f.mapMatrix a b, ha, hb, add_zero]

end Kill

section ContRes
variable {A : Type} [CommRing A] {T T' X : Type} [TopologicalSpace T] [TopologicalSpace T'] [AddCommGroup X]
  [Module A X]

theorem isCont_comp {h : T → X} (hh : ArtinSoluble.IsCont A h) {φ : T' → T} (hφ : Continuous φ) :
    ArtinSoluble.IsCont A (h ∘ φ) := by
  obtain ⟨N, hN, hm, hc⟩ := hh
  exact ⟨N, hN, fun t => hm _, fun n t => (hφ.tendsto t).eventually (hc n (φ t))⟩

end ContRes

section MapChart
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem map_smul_mat (f : R →+* S) (c : R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (c • M).map f = f c • M.map f := by
  ext i k; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem map_chart (f : R →+* S) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (η : Fin (n + 1) → R) :
    (1 + ∑ k, η k • (A - 1) ^ k.1).map f = 1 + ∑ k, f (η k) • (A.map f - 1) ^ k.1 := by
  change f.mapMatrix _ = _
  rw [map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RingHom.mapMatrix_apply, map_smul_mat, ← RingHom.mapMatrix_apply, map_pow, map_sub, map_one]
  rfl

end MapChart
end ArtinAllFieldsProofs.CoefficientLiftEvaluation
