import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.Holomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance GeneralLinearForms.Proofs₂.MellinContinuation GeneralLinearForms.Proofs₂.MellinTransformRecursion

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → FunctionalCoefficientsSmooth → WhittakerMellinHolomorphic := by
  intro hch hhu hrp 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hμ hl hS
  haveI := hμ
  obtain ⟨hB, ν, hν, hk⟩ := hhu 𝕜 μ hμ
  haveI := hB
  obtain ⟨r, N, A, hc⟩ := core hrp hl hS.toSmoothVectorSpace ℓ z hS.ct hS.ty
  have hw : ∀ v ∈ 𝒱, Continuous fun t : 𝕜ˣ => TwistedWhittakerCoefficient R ℓ z v (a1 t) := fun v hv =>
    (WhittakerCutoffContinuation.continuous_of_smoothAt_id ((hrp 𝕜 (1 + l) X R 𝒱 𝔑 ℓ z hS.toSmoothVectorSpace hS.ct).1 v hv).1).comp WhittakerCutoffContinuation.a1_cont
  have hMe : ∀ v i s, DiagonalMellinTransform μ R ℓ z v (i, s) = ∫ t, TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch (i, s) t ∂ν := fun v i s => (hk _).2
  refine ⟨(r : ℝ) + 3, fun v hv i => ⟨?_, ?_⟩, ?_⟩
  · intro s₁ hs₁
    have hs : (r : ℝ) + 3 < s₁.re := hs₁
    apply DifferentiableAt.differentiableWithinAt
    have e : (fun s => DiagonalMellinTransform μ R ℓ z v (i, s)) = fun s => ∫ t, TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch (i, s) t ∂ν := funext fun s => hMe v i s
    rw [e]
    obtain ⟨B, hB⟩ := hS.nb v hv (N + (r + 2 * ⌈s₁.re + 3⌉₊))
    have hm := Nat.le_ceil (s₁.re + 3)
    exact L3 μ ν hk hch _ (hw v hv) i s₁.re _ (hc _ v hv B hB _ (by linarith) (by linarith)) (hc _ v hv B hB _ (by linarith) (by linarith)) s₁ rfl
  · intro s hs
    rw [(hk _).1]
    obtain ⟨B, hB⟩ := hS.nb v hv (N + (r + 2 * ⌈s.re + 1⌉₊))
    have hm := Nat.le_ceil (s.re + 1)
    exact (L2 μ ν hk hch _ (hw v hv) i s _ (hc _ v hv B hB _ (by linarith) hm)).1
  · intro a b ha
    refine ⟨N + (r + 2 * ⌈b + 1⌉₊), A * 2 ^ (r + 2 * ⌈b + 1⌉₊) * ∫ t, gg t ∂ν, fun v hv B hB i s h1 h2 => ?_⟩
    have hm := Nat.le_ceil (b + 1)
    rw [hMe]
    refine (L2 μ ν hk hch _ (hw v hv) i s _ (hc _ v hv B hB _ (by linarith) (by linarith))).2.trans (le_of_eq ?_)
    ring

theorem whittakerMellinAbsoluteBound_of : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → FunctionalCoefficientsSmooth → WhittakerMellinAbsoluteBound := by
  intro _ hhu hrp 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hμ hl hS
  haveI := hμ
  obtain ⟨hB, ν, hν, hk⟩ := hhu 𝕜 μ hμ
  haveI := hB
  obtain ⟨r, N, A, hc⟩ := core hrp hl hS.toSmoothVectorSpace ℓ z hS.ct hS.ty
  have hw : ∀ v ∈ 𝒱, Continuous fun t : 𝕜ˣ => TwistedWhittakerCoefficient R ℓ z v (a1 t) := fun v hv =>
    (WhittakerCutoffContinuation.continuous_of_smoothAt_id ((hrp 𝕜 (1 + l) X R 𝒱 𝔑 ℓ z hS.toSmoothVectorSpace hS.ct).1 v hv).1).comp WhittakerCutoffContinuation.a1_cont
  refine ⟨(r : ℝ) + 1, fun a b ha => ?_⟩
  refine ⟨N + (r + 2 * ⌈b + 1⌉₊), A * 2 ^ (r + 2 * ⌈b + 1⌉₊) * ∫ t, gg t ∂ν, fun v hv B hB σ h1 h2 => ?_⟩
  have hm := Nat.le_ceil (b + 1)
  have h := L2r μ ν hk _ (hw v hv) σ _ (hc _ v hv B hB σ (by linarith) (by linarith))
  rw [(hk _).1, (hk _).2]
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

end GeneralLinearForms.Proofs₂.MellinTransformConvergence
