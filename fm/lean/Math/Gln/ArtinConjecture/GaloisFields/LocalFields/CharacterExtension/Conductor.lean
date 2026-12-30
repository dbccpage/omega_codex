import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.CharacterLowerBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.DirectSumLowerBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.charCond

theorem congr_mono {y : LocalCorrespondence.LF} {ϖ : y.Kˣ} (hϖ : RamanujanSelberg.Unif y.v ϖ) {k l : ℕ} (h : k ≤ l) {z : y.K}
    (hz : ArtinGalois.EllipticPrimeRank.Congr y ϖ l z) : ArtinGalois.EllipticPrimeRank.Congr y ϖ k z := by
  unfold ArtinGalois.EllipticPrimeRank.Congr at *
  refine hz.trans ?_
  rw [norm_pow, norm_pow]
  have h1 : ‖(ϖ : y.K)‖ ≤ 1 := by
    rw [ArtinGaloisProofs.condResLow.unif_norm hϖ]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (ArtinGaloisProofs.condResLow.one_lt_q y).le)
  exact pow_le_pow_of_le_one (norm_nonneg _) h1 h

theorem unr_of {y : LocalCorrespondence.LF} (χ : LocalCorrespondence.WD y 1) (h : ¬ ArtinGalois.EllipticWhittakerLocal.IsRamifiedWeilCharacter χ) : χ.Unr := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := χ.nil
    have hd : (χ.N).det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
    have h0 := eq_zero_of_pow_eq_zero hd
    rw [Matrix.det_fin_one] at h0
    ext i j
    fin_cases i; fin_cases j
    exact h0
  · refine eq_top_iff.2 fun v _ => ?_
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
    intro w hw
    have : χ.ρ w = 1 := by
      by_contra hne
      exact h ⟨w, hw, hne⟩
    rw [this, sub_self, Matrix.mulVecLin_zero, LinearMap.zero_apply]

end ArtinGaloisProofs.charCond

theorem ArtinGalois.LocalClassFieldConductor.charCond_holds : ArtinGalois.LocalClassFieldConductor.CharCond := by
  unfold ArtinGalois.LocalClassFieldConductor.CharCond
  intro a ε r hL x χ ϖ hϖ m
  have hS : LocalCorrespondence.LocalDataNonempty := LocalCorrespondence.Fin1.san LocalCorrespondence.dic
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hS x
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  have hlev := ArtinGaloisProofs.condResLow.psi_cond hD
  obtain ⟨f, c, hf, hc, he⟩ := ArtinGaloisProofs.condSumGe.cond_ex hL χ D hΦ hlev
  rw [ArtinGaloisProofs.condSumGe.conductorExponent_eq_artinConductor hL D hΦ hlev χ hf]
  by_cases hR : ArtinGalois.EllipticWhittakerLocal.IsRamifiedWeilCharacter χ
  · obtain ⟨-, htriv, w0, hw0c, hw0d, hw0⟩ := ArtinGaloisProofs.WeilGroupCharacters.charCond a ε r hL x D χ Φ ϖ f hϖ hD hΦ hR
      ⟨c, hc, fun s => by rw [he s, ArtinGaloisProofs.condResLow.cpow_eq]⟩
    constructor
    · intro hfm w hw hcg
      exact htriv w (ArtinGaloisProofs.charCond.congr_mono hϖ hfm hcg) hw
    · intro h
      by_contra hlt
      exact hw0 (h w0 hw0d (ArtinGaloisProofs.charCond.congr_mono hϖ (by omega) hw0c))
  · have h0 : WeilDeligneDictionary.IsCond χ 0 := ((WeilDeligneDictionary.conductorsS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 x 1 χ).2 (ArtinGaloisProofs.charCond.unr_of χ hR)
    obtain rfl := WeilDeligneDictionary.NewVectorWeilDeligne.cond_uniq hf h0
    exact iff_of_true (Nat.zero_le m) fun w hw _ => by
      by_contra hne
      exact hR ⟨w, hw, hne⟩
