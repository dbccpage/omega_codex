import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessFixedParameters
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ParameterIsoInvariance
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem gen_iso {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (hg : σ.Generic) : τ.Generic := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g a, τ.π g (e a) = e (σ.π g a) := by
    intro g a; simpa using he g a
  intro ψ hψ hψ1
  obtain ⟨W, ⟨Λ, a, hΛ, rfl⟩, hW⟩ := hg ψ hψ hψ1
  refine ⟨fun g => (Λ.comp e.symm.toLinearMap) (τ.π g (e a)), ⟨Λ.comp e.symm.toLinearMap, e a, ?_, rfl⟩, ?_⟩
  · intro u hu hu1 b
    have := hΛ u hu hu1 (e.symm b)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    conv_lhs => rw [← e.apply_symm_apply b, he', e.symm_apply_apply]
    exact this
  · intro h0
    apply hW
    funext g
    have := congrFun h0 g
    simpa [he'] using this

theorem isSum_iso {x : LocalCorrespondence.LF} {n k : ℕ} {d : Fin k → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)} {t : Fin k → ℂ}
    {U U' : LocalCorrespondence.WD x n} (hU : LocalCorrespondence.WD.IsSum V t U) (hI : U.Iso U') : LocalCorrespondence.WD.IsSum V t U' := by
  obtain ⟨hn, j, hj, hr⟩ := hU
  obtain ⟨X, hN, hρ⟩ := hI
  refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have hc : ∀ i, LinearMap.range ((X.val * j i).mulVecLin) =
        (LinearMap.range (j i).mulVecLin).map X.val.mulVecLin := by
      intro i; rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    simp_rw [hc, ← Submodule.map_iSup, hj, Submodule.map_top]
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨Matrix.mulVec (↑X⁻¹ : Matrix (Fin n) (Fin n) ℂ) v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · dsimp only
    rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hr i).1, ← Matrix.mul_assoc]
  · dsimp only
    rw [← Matrix.mul_assoc, hρ w, Matrix.mul_assoc, (hr i).2 w, Matrix.mul_smul, ← Matrix.mul_assoc]

theorem exponentBound_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (hb : HasExponentsBelowHalf σ) : HasExponentsBelowHalf τ := by
  intro a ε rr hL
  obtain ⟨k, d, V, t, h1, h2, hs⟩ := hb a ε rr hL
  exact ⟨k, d, V, t, h1, h2, isSum_iso hs ((hL.2.2.inj x n σ τ).1 h)⟩

theorem iso_of_transport_of_transport {k : Fld} [NumberField k] [IsCMField k] {w w' : RamanujanSelberg.Pl k} {r : ℕ} {σb : LocalCorrespondence.Irr (LocalCorrespondence.lf w') r}
    {σ₂ σ₂' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r} (h : IsConjugateTransport₂ σb σ₂) (h' : IsConjugateTransport₂ σb σ₂') : σ₂.Iso σ₂' := by
  obtain ⟨e, Tr, hc, ha, hT⟩ := h
  obtain ⟨e', Tr', hc', ha', hT'⟩ := h'
  have hd : DenseRange (algebraMap k (LocalCorrespondence.lf w').K) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := k) (v := w')
  have hee : (e : (LocalCorrespondence.lf w').K → (LocalCorrespondence.lf w).K) = e' :=
    hd.equalizer hc hc' (funext fun a => by simp only [Function.comp_apply, ha, ha'])
  have hm : e.toRingHom = e'.toRingHom := RingHom.ext fun z => congrFun hee z
  refine ⟨Tr.symm.trans Tr', fun g z => ?_⟩
  have hg : Matrix.GeneralLinearGroup.map e.toRingHom (Matrix.GeneralLinearGroup.map e.symm.toRingHom g) = g :=
    Matrix.GeneralLinearGroup.ext fun i j => by simp [Matrix.GeneralLinearGroup.map_apply]
  simp only [MonoidHom.one_apply, Units.val_one, one_smul, LinearEquiv.trans_apply]
  have h1 : Tr.symm (σ₂.π g z) = σb.π (Matrix.GeneralLinearGroup.map e.symm.toRingHom g) (Tr.symm z) := by
    rw [LinearEquiv.symm_apply_eq, hT, LinearEquiv.apply_symm_apply, hg]
  rw [h1, hT', ← hm, hg]

end ArtinGaloisProofs.ParameterIsoInvariance
