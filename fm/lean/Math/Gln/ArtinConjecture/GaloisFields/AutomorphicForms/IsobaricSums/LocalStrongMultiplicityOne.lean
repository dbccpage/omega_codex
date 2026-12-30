import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.TwistedSatakeParameters
set_option autoImplicit false
open NumberField Filter Complex
noncomputable section
namespace ArtinGaloisProofs.LocalStrongMultiplicityOne₂
open ArtinGalois.Aut ArtinGalois.Pair
open LocalCorrespondence (lf)

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.LocSMO := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.LocSMO
  intro a ε rr hL F _ _ f g t hf hg htw w V V' hV hV'
  obtain ⟨χf, hn1, -, hχ⟩ := ArtinGalois.IdeleNormCharacters.absT_holds F (-t)
  obtain ⟨m1, pos1, χ, hc⟩ := χf
  dsimp only at hn1 hχ
  subst hn1
  have hP := tw_param f g t htw
  obtain ⟨n, pn, φ, cφ⟩ := f
  obtain ⟨n', pn', φ', cφ'⟩ := g
  dsimp only at hf hg hP V V' hV hV' ⊢
  have hnn : n' = n := by
    have : Infinite (RamanujanSelberg.Pl F) := ArtinGaloisProofs.e_e51.infinite_places₄ F
    obtain ⟨u, hu, ⟨a0, ha⟩, ⟨b0, hb⟩⟩ := (hP.and (hf.and hg)).exists
    have h1 := hb.1
    have h2 := ha.1
    rw [hu a0 b0 ha hb, Multiset.card_map] at h1
    exact h1.symm.trans h2
  subst n'
  have hcq : ∀ u : RamanujanSelberg.Pl F, ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (((-t : ℝ) : ℂ) * I) = ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-((t : ℂ) * I)) :=
    fun u => by congr 1; push_cast; ring
  have hψ0 : ArtinGaloisProofs.e_tw.twist hc φ ≠ 0 := (ArtinGaloisProofs.e_tw.cusp_twist hc cφ).ne
  have hψs : Sph (ArtinGaloisProofs.e_tw.twist hc φ) := by
    filter_upwards [hf] with u hu
    obtain ⟨a0, ha⟩ := hu
    exact ⟨_, ArtinGaloisProofs.e_tw.sat_twist hc ha (hχ u).1⟩
  have H : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u (ArtinGaloisProofs.e_tw.twist hc φ) a → RamanujanSelberg.Sat u φ' a := by
    filter_upwards [hP, hf, hg] with u hu hfu hgu a h
    obtain ⟨a0, ha⟩ := hfu
    obtain ⟨b0, hb⟩ := hgu
    have e1 := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ0 h (ArtinGaloisProofs.e_tw.sat_twist hc ha (hχ u).1)
    simp only [hcq] at e1
    rw [e1, ← hu a0 b0 ha hb]
    exact hb
  obtain ⟨σ', hσ'L, hσ'I⟩ := hV'
  obtain ⟨σ, hσL, hσI⟩ := hV
  have hL' : Loc w (ArtinGaloisProofs.e_tw.twist hc φ) σ' := ArtinGaloisProofs.sameFam.loc_of hψs H hσ'L
  obtain ⟨τ', hτL, e, he⟩ :=
    ArtinGaloisProofs.GlobalParameterIdentity.loc_tw_back hc (-t) (fun u => (hχ u).1) (fun y => (hχ w).2 y) hψs cφ.ne hL'
  have hi : τ'.Iso σ := ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq pn hτL hσL
  have htw' : τ'.IsDetCharacterTwist (ArtinGaloisProofs.WeilDeligneLocalComparison.normPowCharacter (lf w) ((t : ℂ) * I)) σ' := by
    refine ⟨e, fun g y => ?_⟩
    have hne : ((‖(g : Matrix (Fin n) (Fin n) (lf w).K).det‖ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact (Matrix.GeneralLinearGroup.det g).ne_zero
    have hc1 : ((ArtinGaloisProofs.WeilDeligneLocalComparison.normPowCharacter (lf w) ((t : ℂ) * I) (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) *
        ((‖(g : Matrix (Fin n) (Fin n) (lf w).K).det‖ : ℝ) : ℂ) ^ (((-t : ℝ) : ℂ) * I) = 1 := by
      simp only [ArtinGaloisProofs.WeilDeligneLocalComparison.normPowCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
        Matrix.GeneralLinearGroup.val_det_apply]
      rw [← Complex.cpow_add _ _ hne]
      have : (t : ℂ) * I + ((-t : ℝ) : ℂ) * I = 0 := by push_cast; ring
      rw [this, Complex.cpow_zero]
    rw [he g y, smul_smul, hc1, one_smul]
  obtain ⟨X, hXN, hXρ⟩ := hL.2.2.tw (lf w) n τ' σ' _ (ArtinGaloisProofs.WeilDeligneLocalComparison.normPowCharacter_cont (x := lf w) _) htw'
  have hXρ' : ∀ u, (rr _ n σ').ρ u * X.val = LocalCorrespondence.LF.nrm ((t : ℂ) * I) u • (X.val * (rr _ n τ').ρ u) :=
    fun u => by rw [hXρ u, ArtinGaloisProofs.WeilDeligneLocalComparison.normPowCharacter_artin_map hL.1 _ u]
  have hA : V.Iso (rr _ n τ') :=
    ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_trans (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_symm hσI) (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_symm ((hL.2.2.inj _ _ τ' σ).1 hi))
  obtain ⟨Y, hY1, hY2⟩ := iso_tw _ hA X hXN hXρ' hσ'I
  exact isSum_of _ Y hY1 hY2

end ArtinGaloisProofs.LocalStrongMultiplicityOne₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.locSMO_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.LocSMO := ArtinGaloisProofs.LocalStrongMultiplicityOne₂.main
