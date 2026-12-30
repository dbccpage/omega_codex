import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.EquivariantModuloTwistedVectors

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.TransportRankOne.Tra MvPowerSeries Matrix Filter Topology
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv sc_l sc_q)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_P_cont {h h1 : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h1 → ℤ_[p]) : Continuous (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) := by
  classical
  have hσ : Continuous fun a : ℂ_[p] => σ0 • a :=
    (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0)
      (norm_padicAbsGalois_smul σ0)).continuous
  refine continuous_iff_continuousAt.2 fun f0 => (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).2 fun I => ?_
  have e : ∀ f : padicComplexPowerSeries p h, coeff I (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M f) = ∑ J ∈ multiIndicesDegreeLe h (multiIndexTotalDegree I),
      (σ0 • coeff J f) * coeff I (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M (monomial J 1)) := fun f => by
    have h1 : mvSeriesVanishesToOrder (multiIndexTotalDegree I) (f - ∑ J ∈ multiIndicesDegreeLe h (multiIndexTotalDegree I), C (coeff J f) * monomial J 1) := fun K hK => by
      simp only [map_sub, map_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        mem_multiIndicesDegreeLe_iff.2 hK, if_true, sub_self]
    have h2 := tr_P_Z σ0 M _ h1
    rw [map_sub] at h2
    rw [Z_coeff_eq _ h2 le_rfl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, SenEquivariantTransport.semilinearPushforwardRingHom_apply σ0 M (C _), SenEquivariantTransport.semilinear_pushforward_C, coeff_C_mul]
  rw [funext e, e f0]
  exact (continuous_finsetSum _ fun J _ =>
    (hσ.comp (WithPiTopology.continuous_coeff ℂ_[p] J)).mul continuous_const).tendsto f0

theorem derivative_semilinear_transport {h h1 R R1 : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h1 → ℤ_[p])
    (Φ : Matrix (Fin R1) (Fin R) (padicComplexPowerSeries p h1)) {a : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h} {x w : Fin R → padicComplexPowerSeries p h}
    (ha : hasCyclotomicDeriv a x w) : hasCyclotomicDeriv (fun σ => tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) Φ (a ((inertiaConjEquiv σ0).symm σ)))
      (tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) Φ x) (tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) Φ w) := by
  obtain ⟨⟨K, hK, hf⟩, hl⟩ := ha
  have hχ : ∀ σ, inertiaCyclotomicCharVal p ((inertiaConjEquiv σ0).symm σ) = inertiaCyclotomicCharVal p σ := fun σ => by
    rw [← SenEquivariantTransport.cyclotomicChar_conj (isCj_kappa σ0), MulEquiv.apply_symm_apply]
  have hG : Continuous (tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) Φ) := continuous_pi fun i => by
    show Continuous fun x : Fin R → padicComplexPowerSeries p h => ∑ r, Φ i r * SenEquivariantTransport.semilinearPushforwardRingHom σ0 M (x r)
    exact continuous_finsetSum _ fun r _ => continuous_const.mul ((tr_P_cont σ0 M).comp (continuous_apply r))
  have hk : Tendsto (inertiaConjEquiv σ0).symm (sc_l p) (sc_l p) := by
    have := ((κ_symm_cont σ0).continuousWithinAt (s := {σ | inertiaCyclotomicCharVal p σ ≠ 1}) (x := 1)).tendsto_nhdsWithin
      (t := {σ | inertiaCyclotomicCharVal p σ ≠ 1}) fun σ hσ => by rw [Set.mem_setOf_eq, hχ]; exact hσ
    rwa [map_one] at this
  refine ⟨⟨K.comap (inertiaConjEquiv σ0).symm.toMonoidHom, hK.preimage (κ_symm_cont σ0), fun σ hσ h1 => ?_⟩,
    ((hG.tendsto w).comp (hl.comp hk)).congr fun σ => ?_⟩
  · beta_reduce
    rw [hf ((inertiaConjEquiv σ0).symm σ) hσ ((hχ σ).trans h1)]
  · have e : σ0 • sc_q ((inertiaConjEquiv σ0).symm σ) = sc_q σ := by
      rw [sc_q, sc_q, hχ]
      exact (map_inv₀ (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0) _).trans
        (congrArg _ (SenEquivariantTransport.iota_fix σ0 _))
    simp only [Function.comp_apply]
    rw [smul_eq_C_smul_vector, LinearMap.map_smulₛₗ, map_sub, SenEquivariantTransport.semilinearPushforwardRingHom_apply σ0 M (C _), SenEquivariantTransport.semilinear_pushforward_C, e, ← smul_eq_C_smul_vector]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
