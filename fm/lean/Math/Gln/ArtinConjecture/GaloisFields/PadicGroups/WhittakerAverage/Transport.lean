import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
set_option autoImplicit false
open IsDedekindDomain NumberField
noncomputable section
namespace ArtinGaloisProofs.WhittakerModelTransport

theorem equiv_eq {F : Type} [Field F] [NumberField F] {w w' : RamanujanSelberg.Pl F} (c : F → F)
    (e e₀ : (LocalCorrespondence.lf w').K ≃+* (LocalCorrespondence.lf w).K) (he : Continuous e) (he₀ : Continuous e₀)
    (h : ∀ a : F, e (algebraMap F _ a) = algebraMap F _ (c a))
    (h₀ : ∀ a : F, e₀ (algebraMap F _ a) = algebraMap F _ (c a)) : e = e₀ :=
  RingEquiv.ext (congrFun (DenseRange.equalizer (HeightOneSpectrum.denseRange_algebraMap F w')
    he he₀ (funext fun a => (h a).trans (h₀ a).symm)))

theorem whittaker_transport_mem {x y : LocalCorrespondence.LF} {r : ℕ} (σb : LocalCorrespondence.Irr x r) (σ₂ : LocalCorrespondence.Irr y r) (e : x.K ≃+* y.K)
    (Tr : σb.V ≃ₗ[ℂ] σ₂.V)
    (hTr : ∀ (g : x.G r) b, Tr (σb.π g b) = σ₂.π (Matrix.GeneralLinearGroup.map e.toRingHom g) (Tr b))
    (χ : AddChar x.K Circle) (W : x.G r → ℂ) (hW : W ∈ σb.Wh χ) :
    (fun c => W (Matrix.GeneralLinearGroup.map e.symm.toRingHom c)) ∈
      σ₂.Wh (χ.compAddMonoidHom e.symm.toAddMonoidHom) := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have key : ∀ (c : y.G r) (b : σ₂.V),
      Tr.symm (σ₂.π c b) = σb.π (Matrix.GeneralLinearGroup.map e.symm.toRingHom c) (Tr.symm b) := by
    intro c b
    apply Tr.injective
    rw [Tr.apply_symm_apply, hTr, Tr.apply_symm_apply]
    have hc : Matrix.GeneralLinearGroup.map e.toRingHom
        (Matrix.GeneralLinearGroup.map e.symm.toRingHom c) = c := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      simp [Matrix.GeneralLinearGroup.map]
    rw [hc]
  refine ⟨Λ.comp Tr.symm.toLinearMap, Tr a, ?_, ?_⟩
  · intro u hu h1 b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [key, hΛ]
    · congr 2
      simp only [AddChar.compAddMonoidHom_apply]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [Matrix.GeneralLinearGroup.map]
    · intro i j hij
      simp [Matrix.GeneralLinearGroup.map, hu hij]
    · intro i
      simp [Matrix.GeneralLinearGroup.map, h1 i]
  · funext c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [key, Tr.symm_apply_apply]

end ArtinGaloisProofs.WhittakerModelTransport

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.whittakerConjTransport_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.WhittakerConjTransport := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.WhittakerConjTransport
  intro k _ _ w w' r σb σ₂ hT e he hea χ W hW
  obtain ⟨e₀, Tr, he₀, he₀a, hTr⟩ := hT
  have h : e = e₀ := ArtinGaloisProofs.WhittakerModelTransport.equiv_eq _ e e₀ he he₀ hea he₀a
  subst h
  exact ArtinGaloisProofs.WhittakerModelTransport.whittaker_transport_mem σb σ₂ e Tr hTr χ W hW
