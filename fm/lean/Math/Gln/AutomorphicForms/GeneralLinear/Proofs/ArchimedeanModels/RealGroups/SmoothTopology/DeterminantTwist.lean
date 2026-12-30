import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.DeterminantPowerBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothDeterminantTwist
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.MatrixDerivatives

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → DetCharacterShiftsDiagonalOperators → FunctionalCoefficientsSmooth := by
  intro _ hchd 𝕜 _ n X _ _ R 𝒱 𝔑 ℓ z hR hℓ
  have hm : Sm (fun g : GL (Fin n) 𝕜 => mp g.val.det z) := by
    have := (hchd 𝕜 n ((0 : ℤ), z)).1
    have e : (fun g : GL (Fin n) 𝕜 => ch ((0 : ℤ), z) (dt g)) = fun g : GL (Fin n) 𝕜 => mp g.val.det z := by
      ext g
      simp only [ArchimedeanWhittaker.ch, mp, zpow_zero, one_mul]
      rfl
    rwa [e] at this
  refine ⟨fun v hv => ⟨smooth_mul₃ (hR.smoothAtAndDerivativeEq ℓ hℓ v hv).1 hm, fun p g => ?_⟩, ?_⟩
  · have h1 := has_lie (hR.smoothAtAndDerivativeEq ℓ hℓ v hv).1 (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) g
    have h2 := has_mp (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) g z
    have h3 := (h1.mul h2).deriv
    have h4 : lie (MonoidHom.id _) (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) (fun g => ℓ (R g v)) g = ℓ (R g (vectorDerivative R p v)) :=
      (hR.smoothAtAndDerivativeEq ℓ hℓ v hv).2 p g
    rw [h4, tr_re] at h3
    have h5 : fld p (TwistedWhittakerCoefficient R ℓ z v) g = ℓ (R g (vectorDerivative R p v)) * mp (g * ex (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) 0).val.det z +
        ℓ (R (g * ex (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) 0) v) * (mp g.val.det z * (z * ((dd 𝕜 * (if p.1 = p.2.1 ∧ p.2.2 = false then 1 else 0) : ℝ) : ℂ))) := h3
    rw [h5, ex_zero, mul_one]
    unfold TwistedWhittakerCoefficient
    split_ifs <;> push_cast <;> ring
  · obtain ⟨N, C₀, hN⟩ := hℓ
    obtain ⟨K, M, hK⟩ := hR.ng N
    obtain ⟨q, hq⟩ := mp_pow (𝕜 := 𝕜) (n := n) z
    refine ⟨M + n * q, N, C₀ * K * (n.factorial : ℝ) ^ q, fun v hv B hB g C hC hg => ?_⟩
    have a1 := hN _ (hR.tr v hv g) _ (hK v hv B g C hC hg hB)
    have a2 := hq g C hC hg
    unfold TwistedWhittakerCoefficient
    rw [norm_mul]
    calc ‖ℓ (R g v)‖ * ‖mp g.val.det z‖ ≤ (C₀ * (K * C ^ M * B)) * ((n.factorial : ℝ) ^ q * C ^ (n * q)) :=
          mul_le_mul a1 a2 (norm_nonneg _) ((norm_nonneg _).trans a1)
      _ = _ := by rw [pow_add]; ring

end GeneralLinearForms.Proofs₂.SmoothDeterminantTwist
