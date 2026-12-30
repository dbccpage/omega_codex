import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RankOneExponential
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.BlockDeterminant

open Filter Complex MeasureTheory Matrix
open scoped Classical Topology ContDiff ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingRankOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions RamanujanSelberg
open GeneralLinearForms.Proofs₂.MatrixDerivatives (Sm ex)

variable {𝕜 : Type} [RCLike 𝕜]

theorem apply_mul_eq_character_mul {f : GL (Fin 1) 𝕜 → ℂ} (hf : Sm f) (α β : ℂ) (h1 : ∀ g, lie (MonoidHom.id _) (single 0 0 1) f g = α * f g)
    (h2 : ∀ g, lie (MonoidHom.id _) (single 0 0 RCLike.I) f g = β * f g) (x : CharacterEntry)
    (hx : ∀ y : 𝕜, I * x.1 * (RCLike.im y : ℝ) + x.2 * dd 𝕜 * (RCLike.re y : ℝ) = α * (RCLike.re y : ℝ) + β * (RCLike.im y : ℝ))
    (g : GL (Fin 1) 𝕜) (y : 𝕜) : f (g * eY y) = ch x (dt (eY y)) * f g := by
  rw [feY hf α β h1 h2, character_exp x _ y (dt_eY_eq_exp y), hx]

theorem hi_one (u : Fin 1 → Fin 0 → 𝕜) : (hi u : GL (Fin (1 + 0)) 𝕜) = 1 := by
  apply gl_one_ext_det (g := hi u) (h := 1)
  show (hi u).val.det = (1 : GL (Fin (1 + 0)) 𝕜).val.det
  have : (hi u).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of u) 0 1) := rfl
  rw [this, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]; simp

theorem block_one_eq_one (y : GL (Fin 0) 𝕜) : (bl (1 : GL (Fin 1) 𝕜) y : GL (Fin (1 + 0)) 𝕜) = 1 := by
  rw [Subsingleton.elim y 1]
  apply Units.ext
  simp [bl]

variable [MeasurableSpace 𝕜] {μ : Measure 𝕜} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {R : GL (Fin (1 + 0)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X}
  {𝔑 : ℕ → X → ℝ → Prop} {ℓ : X →ₗ[ℂ] ℂ} {z : ℂ} {p p' : Multiset ℂ} {kL kR : 𝕜ˣ → ℂ}

theorem fin (hS : WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR) (c : ℂ) (x : CharacterEntry) (hne : ∃ v ∈ 𝒱, ℓ (v + c • R (-1) v) ≠ 0)
    (hk : ∀ v ∈ 𝒱, ∀ g, TwistedWhittakerCoefficient R ℓ z (v + c • R (-1) v) g = ch x (dt g) * ℓ (v + c • R (-1) v)) :
    ∃ x ℓ', IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ' ∧ (∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient R ℓ' z v)) ∧ ∀ v ∈ 𝒱, (∀ g, ℓ (R g v) = 0) → ℓ' v = 0 := by
  have hT : ∀ v, (ℓ + c • (ℓ ∘ₗ (R (-1)).toLinearMap)) v = ℓ (v + c • R (-1) v) := fun v => by simp
  have hm : ∀ v ∈ 𝒱, v + c • R (-1) v ∈ 𝒱 := fun v hv => 𝒱.add_mem hv (𝒱.smul_mem c (hS.tr v hv (-1)))
  have hW : ∀ v, TwistedWhittakerCoefficient R (ℓ + c • (ℓ ∘ₗ (R (-1)).toLinearMap)) z v = TwistedWhittakerCoefficient R ℓ z (v + c • R (-1) v) := fun v => by
    funext g
    unfold TwistedWhittakerCoefficient
    have e : R (-1) (R g v) = R g (R (-1) v) := by
      have h1 : R (-1) * R g = R g * R (-1) := by rw [← map_mul, ← map_mul]; simp
      exact congrArg (fun T : X →L[ℂ] X => T v) h1
    rw [hT, map_add (R g), map_smul (R g), e]
  refine ⟨x, ℓ + c • (ℓ ∘ₗ (R (-1)).toLinearMap), ⟨?_, ?_, ?_, ?_, ?_⟩, fun v hv => ?_, fun v hv h => ?_⟩
  · obtain ⟨v, hv, h⟩ := hne; exact ⟨v, hv, by rw [hT]; exact h⟩
  · obtain ⟨N, C, hC⟩ := hS.ct
    obtain ⟨K, M, hK⟩ := hS.ng N
    refine ⟨N, C + ‖c‖ * (C * (K * ArchimedeanParameters.bn (-1 : GL (Fin (1 + 0)) 𝕜) ^ M)), fun v hv B hB => ?_⟩
    rw [hT, map_add, map_smul]
    have h1 := hC v hv B hB
    have h2 := hC _ (hS.tr v hv (-1)) _ (hK v hv B (-1) _ (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_ge_one _) (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.Bn_bn_self _) hB)
    calc _ ≤ ‖ℓ v‖ + ‖c‖ * ‖ℓ (R (-1) v)‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ C * B + ‖c‖ * (C * (K * ArchimedeanParameters.bn (-1 : GL (Fin (1 + 0)) 𝕜) ^ M * B)) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = _ := by ring
  · intro v hv u; rw [hi_one, map_one]; rfl
  · intro v hv t
    rw [hW, hk v hv, hT, GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank.dt_bl_eq_mul, (show dt (1 : GL (Fin 0) 𝕜) = 1 from map_one _), mul_one]
    simp [mp]
  · intro v hv y _
    rw [block_one_eq_one, map_one]
    simp [sup, ek]
  · rw [hW]; exact hS.fe _ (hm v hv)
  · rw [hT, map_add, map_smul, h (-1)]
    have := h 1; rw [map_one] at this
    simpa using this

end GeneralLinearForms.Proofs₂.PeelingRankOne
