import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.TwistLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation

theorem main : ConverseTheoremPreliminaries.St_base → ProductsFromTransfers.LebesgueMeasureSelfDual → ArchimedeanParameters.St_nz → EisensteinSums.MirabolicCoefficientProperties → LevelFunctionalEquation.St_tw := by
  intro hB hsd hnz hC k _ _ _ _ A S M _ _ _ m h0 φ hφ b L κ N a χ e hMk hD hCh le
  obtain ⟨hPar, hL, hκ, 𝒰, hU, hSat, hK⟩ := hMk
  have hχ := hD.ch
  have X1 : (CharacterCompDet hB hχ : AdelicBoundedContinuous k m) * star (CharacterCompDet hB hχ) = 1 := TX_mul_star_eq_one hB hχ
  have back : ∀ v : AdelicBoundedContinuous k m, v * CharacterCompDet hB hχ * star (CharacterCompDet hB hχ) = v := fun v => by rw [mul_assoc, X1, mul_one]
  have back' : ∀ v : AdelicBoundedContinuous k m, v * star (CharacterCompDet hB hχ) * CharacterCompDet hB hχ = v := fun v => by rw [mul_assoc, mul_comm (star _), X1, mul_one]
  have χ0 : ∀ z, χ z ≠ 0 := fun z h => by have := hχ.abs z; rw [h, norm_zero] at this; exact zero_ne_one this
  have hU' : ∀ v : AdelicBoundedContinuous k m, v ∈ 𝒰 → (v * CharacterCompDet hB hχ = 0 ∨ InCuspidalClass ⟨m, h0, tx χ φ, isCuspForm_twist₂ hB hχ hφ⟩ (v * CharacterCompDet hB hχ : AdelicBoundedContinuous k m)) ∧ Lev Set.univ (N ^ 2) (v * CharacterCompDet hB hχ : AdelicBoundedContinuous k m) ∧
      Continuous (fun x : GL (Fin m) (EE k) => RightTranslationOperator₂ (jE x) (v * CharacterCompDet hB hχ)) := by
    intro v hv
    obtain ⟨h1, h2, h3, _⟩ := hU.2 v hv
    refine ⟨?_, level_sq_twist hB hD le h2, ?_⟩
    · rcases h1 with h | h
      · left; rw [h, zero_mul]
      · right; exact closure_twist hB hD le hCh m h0 φ hφ v h h2
    · simp only [rightTranslate_mul_characterCompDet hB hD]
      exact (mR (CharacterCompDet hB hχ)).continuous.comp h3
  refine ⟨tx χ φ, isCuspForm_twist₂ hB hχ hφ, tx χ κ, ⟨fun v hv => satake_twist₂ hB hχ (hPar v hv) (hCh v hv), hL, ?_, 𝒰.comap (mR (star (CharacterCompDet hB hχ) : AdelicBoundedContinuous k m)).toLinearMap, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [tx, map_one, mul_one]; exact hκ
  · exact hU.1.preimage (mR (star (CharacterCompDet hB hχ))).continuous
  · intro v hv
    have hv' : v * star (CharacterCompDet hB hχ) ∈ 𝒰 := hv
    obtain ⟨h1, h2, h3⟩ := hU' _ hv'
    rw [back'] at h1 h2
    simp only [back'] at h3
    refine ⟨h1, h2, h3, fun x => ?_⟩
    show RightTranslationOperator₂ (jE x) v * star (CharacterCompDet hB hχ) ∈ 𝒰
    rw [← Rt_jE_mul_star_TX hB hD]
    exact (hU.2 _ hv').2.2.2 x
  · intro v hv u hu
    have hv' : v * star (CharacterCompDet hB hχ) ∈ 𝒰 := hv
    have := satake_twist₂ hB hχ (hSat _ hv' u hu) (hCh u hu)
    rw [← coe_mul_characterCompDet hB hχ, back'] at this
    exact this
  · intro F hF
    obtain ⟨v, hv, s1, s2, s3, ⟨y₀, g0, k0⟩, s5⟩ := hK F hF
    refine ⟨v * CharacterCompDet hB hχ, ?_, smooth_mul_characterCompDet hB hD v s1, archSmooth_twist hB hD A v s2, s3, ⟨y₀, g0, mul_ne_zero k0 (χ0 _)⟩, fun y x hy => ?_⟩
    · show v * CharacterCompDet hB hχ * star (CharacterCompDet hB hχ) ∈ 𝒰
      rw [back]; exact hv
    · rw [coe_mul_characterCompDet, fourierCoefficient_twist]
      simp only [tx]
      rw [s5 y x hy, char_det_mul_jE hB hD]; ring
  · intro y x hy hy' hx
    simp only [tx]
    rw [kap hB hsd hnz hC A S ⟨m, h0, φ, hφ⟩ M L κ hL 𝒰 hU hK y x hy hy' (near_up hx le), map_mul, map_mul, ((hB.mat _ _).z0 y).2.2.2.2.2.2 hy]
    simp only [map_one, one_mul, mul_one]; ring

end GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
