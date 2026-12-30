import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseCentralCharacter.FiniteDeterminant
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseArchimedeanParameters

section core
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)

theorem core (c : Fam F) {N : ℕ} (h : N = c.n) (hN : N = 1) (ψ : AutomorphicRepresentation.Fam F N) (π' : Cusp k (Fin N))
    (hfp : AutomorphicRepComparison.FamPar σ ψ (AutomorphicRepComparison.famC π')) (u' : π'.Unitary) (hX : IsSameParameterFamily c (h ▸ ψ)) :
    ∃ χ : Hecke k, UH χ ∧
      (∀ v, ∃ (m : ℕ) (W : LocalCorrespondence.WD (LocalCorrespondence.lf v) m), m = 1 ∧ WeilDeligneDictionary.FinPar σ v W (χ.cusp.par (ptV k (AutomorphicRepresentationsGL.plE σ v))) ∧
        ∀ w, (W.ρ w).det = ((c.fin v).ρ w).det) ∧
      (∀ (τ : F →+* ℂ) (hτ : (InfinitePlace.mk τ).IsReal) (h' : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal),
        c.re (InfinitePlace.mk τ) hτ = χ.cusp.parR ⟨_, h'⟩) ∧
      ∀ (τ : F →+* ℂ) (hτ : (InfinitePlace.mk τ).IsComplex),
        (if τ = (InfinitePlace.mk τ).embedding then c.co (InfinitePlace.mk τ) hτ
          else (c.co (InfinitePlace.mk τ) hτ).map fun a => (-a.1, a.2)) = AdmissibleField.In.atEm (AutomorphicRepComparison.famC χ.cusp) (τ.comp σ.toRingHom) := by
  obtain ⟨cn, cfin, cre, cco, cdR, cdC, cunr⟩ := c
  dsimp only at h hX ⊢
  subst h
  subst hN
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π'
  refine ⟨χ, (Hecke.unitary_iff χ).1 u', fun v => ⟨1, ψ.fin v, rfl, hfp.1 v, fun w => ?_⟩, fun τ hτ h' => ?_, fun τ hτ => ?_⟩
  · obtain ⟨X, -, hw⟩ := hX.1 v
    exact ArtinGaloisProofs.DeterminantEqualityAllPlaces.det_conj _ _ X (hw w)
  · have hr : ArchimedeanWeilGroup.IsRealEmbedding τ := InfinitePlace.isReal_mk_iff.1 hτ
    exact ArtinGaloisProofs.e_small.reEq hr (τ.comp σ.toRingHom) h' (hfp.2 τ) (hX.2.1 τ hτ)
  · have hr : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ := fun h => (InfinitePlace.not_isReal_iff_isComplex.2 hτ) (InfinitePlace.isReal_mk_iff.2 h)
    have ht : ¬ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
      fun h => hr ((ArtinGaloisProofs.e_small.isReal_comp σ τ).1 (InfinitePlace.isReal_mk_iff.1 h))
    exact ArtinGaloisProofs.e_small.coEq hr (τ.comp σ.toRingHom) ht (hfp.2 τ) (hX.2.2 τ hτ)
end core

section tau
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)
theorem re_tau (w : RP k) : ∃ (τ : F →+* ℂ) (_ : (InfinitePlace.mk τ).IsReal)
    (h' : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal), (⟨_, h'⟩ : RP k) = w := by
  set τ : F →+* ℂ := w.1.embedding.comp σ.symm.toRingHom with hτ
  have hmk : InfinitePlace.mk (τ.comp σ.toRingHom) = w.1 := by rw [hτ, comp_emb, InfinitePlace.mk_embedding]
  have h' : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := hmk ▸ w.2
  have hr : ComplexEmbedding.IsReal w.1.embedding := InfinitePlace.isReal_iff.1 w.2
  have h : (InfinitePlace.mk τ).IsReal := by
    rw [InfinitePlace.isReal_mk_iff]; exact hr.comp _
  exact ⟨τ, h, h', Subtype.ext hmk⟩

theorem co_tau (w : CP k) : ∃ (τ : F →+* ℂ) (_ : (InfinitePlace.mk τ).IsComplex),
    τ.comp σ.toRingHom = w.1.embedding := by
  set τ : F →+* ℂ := w.1.embedding.comp σ.symm.toRingHom with hτ
  have h : (InfinitePlace.mk τ).IsComplex := by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff]
    intro hr
    have : ComplexEmbedding.IsReal w.1.embedding := by rw [← comp_emb σ w.1]; exact hr.comp _
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 this)
  exact ⟨τ, h, by rw [hτ, comp_emb]⟩
end tau

theorem unitaryHeckeCharacterOfDeterminant_of (hF : FinDet) : UnitaryHeckeCharacterOfDeterminant := by
  unfold UnitaryHeckeCharacterOfDeterminant
  intro L2 Lc Le Bo Mn Op a ε r hL k _ F _ _ σ n φ hn hsm hdet φX φ₀ hPF
  obtain ⟨f, t, c, hf1, hc1, hfc, hRk⟩ := ArtinGaloisProofs.DeterminantCharacterGroup.exists_rank_one_form_of_detOK hL Mn hdet
  obtain ⟨-, oR, oC⟩ := Mn.compOne a ε r hL F f c hf1 hfc
  have ht : t = 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    by_cases hw : w.IsReal
    · obtain ⟨e, u, hce, -⟩ := oR w hw
      have h2 := re_realDet_eq_zero_of_small _ (hsm.2.1 w hw)
      rw [hRk.2.1 w hw, hce] at h2
      simpa [detReal] using h2
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
      obtain ⟨kk, u, hce, -⟩ := oC w hw'
      have h2 := re_complexDet_eq_zero_of_small _ (hsm.2.2 w hw')
      rw [hRk.2.2 w hw', hce] at h2
      simpa [detComplex] using h2
  subst ht
  have smooth_and_finite_normalizedLeviTranslate : ∀ v w, ((φ.fin v).ρ w).det = ((c.fin v).ρ w).det := fun v w => by
    rw [hRk.1 v w]; simp [LocalCorrespondence.LF.nrm]
  have dR : ∀ w hw, detReal (φ.re w hw) = detReal (c.re w hw) := fun w hw => by
    rw [hRk.2.1 w hw]; simp
  have dC : ∀ w hw, detComplex (φ.co w hw) = detComplex (c.co w hw) := fun w hw => by
    rw [hRk.2.2 w hw]; simp
  obtain ⟨hfn, π, ψ, ⟨hcusp, hunit, -⟩, hrec, hFX⟩ := hfc
  obtain ⟨π', hl⟩ := (L2.liftC a ε r hL k F σ f.n).1 π hcusp
  obtain ⟨χ, hU, hW, hre', hco'⟩ := core σ c hfn hf1 ψ π' ((hl.rc ψ).1 hrec) (hl.uni.1 hunit) hFX
  obtain ⟨-, h2, h3, h4, h5, -⟩ := hPF
  refine ⟨χ, hU, hU, ?_, ?_, ?_⟩
  · intro u D hD hs
    obtain ⟨v, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective u
    obtain ⟨m, W, hm, hWp, hWd⟩ := hW v
    exact hF L2 Lc Le Bo Mn Op a ε r hL k F σ v φ.n m (φ.fin v) W χ _ hm (by rw [hn]; omega) (h2 v) hWp
      (fun w => (smooth_and_finite_normalizedLeviTranslate v w).trans (hWd w).symm) (h5 _).1 (by rw [(h5 _).2, hn]) D hD hs
  · intro w x
    obtain ⟨τ, h, h', rfl⟩ := re_tau σ w
    obtain ⟨e, t', x', hχ⟩ := AutomorphicRepresentationsGL.char_real (χ.re ⟨_, h'⟩) (χ.re_cont _)
    have hp := AutomorphicRepresentationsGL.Hecke.parR_cusp LocalCoefficients.locInf χ ⟨_, h'⟩ e t' x' hχ
    rw [h3 τ h h', dR, hre' τ h h', hp, hχ]
    cases e <;> simp [detReal]
  · intro w z
    obtain ⟨τ, h, hτ⟩ := co_tau σ w
    obtain ⟨kk, u, hp, hχ⟩ := AutomorphicRepresentationsGL.Hecke.exists_complexParam_cusp LocalCoefficients.locInf χ w
    have e1 := h4 τ h
    have e2 := hco' τ h
    rw [hτ, atEm_emb] at e1
    rw [hτ, atEm_emb] at e2
    have e3 : (AutomorphicRepComparison.famC χ.cusp).co w = χ.cusp.parC w := rfl
    rw [e3, hp] at e2
    have key : detComplex (φ₀.co w) = (kk, u) := by
      have : detComplex ({(kk, u)} : Multiset (ℤ × ℂ)) = (kk, u) := by simp [detComplex]
      rw [e1, ← this, ← e2]
      split_ifs
      · exact dC _ _
      · rw [AdmissibleField.In.cjC, complexDet_conj, complexDet_conj, dC]
    rw [hχ, key]

end ArtinGaloisProofs.ConverseArchimedeanParameters
