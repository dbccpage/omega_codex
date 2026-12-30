import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOnVectors

open Complex Matrix RamanujanSelberg
open scoped ComplexConjugate ContDiff

namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacter
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

theorem smoothAt_conj₃ {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (h : SmoothAt (MonoidHom.id _) F) : SmoothAt (MonoidHom.id _) fun g => conj (F g) := by
  intro g
  obtain ⟨Φ, hΦ, he⟩ := h g
  refine ⟨fun x => conj (Φ x), ?_, fun y => congrArg conj (he y)⟩
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hΦ

theorem main : FunctionalCoefficientsSmooth → CapelliOperatorOnVectors → DominatedFunctionalCoefficients := by
  intro rp2 cpv 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR ℓ' hS hct hK v hv
  have hR := hS.toSmoothVectorSpace
  have hmp : ∀ g : GL (Fin (1 + l)) 𝕜, mp g.val.det z ≠ 0 := fun g => exp_ne_zero _
  have hK' : ∀ e ∈ 𝒱, (∀ g, TwistedWhittakerCoefficient R ℓ z e g = 0) → ∀ g, TwistedWhittakerCoefficient R ℓ' z e g = 0 := by
    intro e he h g
    have h1 : ℓ' (R g e) = 0 := hK _ (hR.tr e he g) fun g' => by
      have := h (g' * g)
      unfold TwistedWhittakerCoefficient at this
      rw [map_mul, ContinuousLinearMap.mul_apply] at this
      exact (mul_eq_zero.1 this).resolve_right (hmp _)
    unfold TwistedWhittakerCoefficient; rw [h1, zero_mul]
  have hlinW : ∀ (lm : X →ₗ[ℂ] ℂ) (a : ℂ) (e e' : X) g, TwistedWhittakerCoefficient R lm z (e - a • e') g = TwistedWhittakerCoefficient R lm z e g - a * TwistedWhittakerCoefficient R lm z e' g := by
    intro lm a e e' g
    unfold TwistedWhittakerCoefficient
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul]; ring
  have hsm := ((rp2 𝕜 (1 + l) X R 𝒱 𝔑 ℓ' z hR hct).1 v hv).1
  obtain ⟨hc1, _, hi1⟩ := hS.ia v hv
  obtain ⟨hc2, _, hi2⟩ := hS.ib v hv
  refine ⟨⟨hc1, hsm, fun u g => ?_⟩, ⟨hc2, smoothAt_conj₃ _ hsm, fun u g => ?_⟩⟩
  · obtain ⟨m1, _, hcp⟩ := cpv 𝕜 (1 + l) X R 𝒱 𝔑 hR v hv (u + z)
    obtain ⟨_, _, hcp0⟩ := cpv 𝕜 (1 + l) X R 𝒱 𝔑 hR v hv u
    have h0 := hK' (capelliDetVector R 1 (u + z) v - (p.map (u + ·)).prod • v) (𝒱.sub_mem m1 (𝒱.smul_mem _ hv)) (fun g' => by
      rw [hlinW, ← (hcp0 ℓ z hS.ct g').1, hi1 u g', sub_self]) g
    rw [hlinW, sub_eq_zero] at h0
    rw [(hcp0 ℓ' z hct g).1, h0]
  · obtain ⟨_, m2, _⟩ := cpv 𝕜 (1 + l) X R 𝒱 𝔑 hR v hv (conj u + z)
    obtain ⟨_, _, hcp0⟩ := cpv 𝕜 (1 + l) X R 𝒱 𝔑 hR v hv u
    have h0 := hK' (capelliDetVector R (-1) (conj u + z) v - conj (((p'.map conj).map (u + ·)).prod) • v) (𝒱.sub_mem m2 (𝒱.smul_mem _ hv)) (fun g' => by
      have h1 := (hcp0 ℓ z hS.ct g').2
      rw [hi2 u g'] at h1
      have h2 := congrArg conj h1
      rw [map_mul, conj_conj, conj_conj] at h2
      rw [hlinW, ← h2, sub_self]) g
    rw [hlinW, sub_eq_zero] at h0
    rw [(hcp0 ℓ' z hct g).2, h0, map_mul, conj_conj]

end GeneralLinearForms.Proofs₂.InfinitesimalCharacter
