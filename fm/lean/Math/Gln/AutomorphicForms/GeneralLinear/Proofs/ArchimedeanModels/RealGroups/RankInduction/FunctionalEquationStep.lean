import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedKernels

open Complex Matrix RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.RankFunctionalEquationStep
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → GeneralLinearForms.ArchimedeanRankinSelberg.St_dn → CoefficientsModerateGrowth → LowerBlockFunctionalEquation := by
  intro chh dn lgW 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 z kL kR x ℓ' hμ hR hP hL hRk hFE v hv
  obtain ⟨hmd, hpos, _⟩ := chh 𝕜
  have mpm : ∀ a b : 𝕜, a ≠ 0 → b ≠ 0 → ∀ s : ℂ, mp (a * b) s = mp a s * mp b s := by
    intro a b ha hb s
    unfold mp
    rw [hmd, Real.log_mul (hpos a ha).ne' (hpos b hb).ne']
    push_cast
    rw [mul_add, exp_add]
  have mpa : ∀ (a : 𝕜) (s s' : ℂ), mp a (s + s') = mp a s * mp a s' := by
    intro a s s'; unfold mp; rw [add_mul, exp_add]
  have hdn : ∀ g : GL (Fin (1 + l)) 𝕜, g.val.det ≠ 0 := fun g => ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have dhi : ∀ u : Fin 1 → Fin l → 𝕜, (hi u).val.det = 1 := by
    intro u; simp [hi, Matrix.det_fromBlocks_zero₂₁]
  have dbl : ∀ h : GL (Fin l) 𝕜, (bl (1 : GL (Fin 1) 𝕜) h).val.det = h.val.det := by
    intro h; simp [bl, Matrix.det_fromBlocks_zero₂₁]
  have h1 := dn 𝕜 μ hμ l x 0 kL kR (TwistedWhittakerCoefficient R ℓ' z v) hL hRk (lgW 𝕜 (1 + l) X R 𝒱 𝔑 ℓ' z hR hP.ct v hv)
    (fun u g => by
      unfold TwistedWhittakerCoefficient
      rw [map_mul, ContinuousLinearMap.mul_apply, hP.hi _ (hR.tr v hv g) u, Units.val_mul, Matrix.det_mul, dhi, one_mul])
    (fun t g => by
      have h2 := hP.tor (R g v) (hR.tr v hv g) t
      unfold TwistedWhittakerCoefficient at h2 ⊢
      rw [map_mul, ContinuousLinearMap.mul_apply, Units.val_mul, Matrix.det_mul, mpm _ _ (hdn _) (hdn _)]
      linear_combination (mp g.val.det z) * h2)
    (hFE v hv) 1
  rw [zero_add] at h1
  have e : (fun h : GL (Fin l) 𝕜 => TwistedWhittakerCoefficient R ℓ' z v (bl 1 h * 1) * mp h.val.det (1 / 2)) = TwistedWhittakerCoefficient (R.comp blockOneEmbedding) ℓ' (z + 1 / 2) v := by
    funext h
    unfold TwistedWhittakerCoefficient
    rw [mul_one, dbl, mpa, mul_assoc]
    rfl
  rw [e] at h1
  exact h1

end GeneralLinearForms.Proofs₂.RankFunctionalEquationStep
