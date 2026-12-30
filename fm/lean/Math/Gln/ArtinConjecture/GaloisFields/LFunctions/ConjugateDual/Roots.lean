import Gln.ArtinConjecture.GaloisFields.LFunctions.ConjugateDual.ConjugatePlace
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.SingleFormParameter
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DualFrobeniusRoots₂
open LocalCorrespondence LocalCorrespondence.LF Matrix

theorem iso_refl' {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun _ => by simp⟩

theorem main_aux (hLLC : LocalCorrespondence.LLC) (hSat : ArtinGalois.TopN.SatRec) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] (F P : RamanujanSelberg.Form k)
    (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) P.n) (h : F.n = P.n)
    (hex : ∃ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) F.n, ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) F.φ σ')
    (hall : ∀ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) F.n, ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) F.φ σ' →
      ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) P.n, σ.IsDual τ ∧ ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport (h ▸ σ') τ)
    (Vd : LocalCorrespondence.WD (LocalCorrespondence.lf w) P.n) (hVd : (rr (LocalCorrespondence.lf w) P.n σ).IsDual Vd) (Φ : (LocalCorrespondence.lf w).W) (hΦ : deg Φ = -1)
    (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy = ((ArtinGalois.PW.roots F (ArtinGalois.PW.conjOf w)).map fun α => 1 - α * c).prod := by
  obtain ⟨nF, posF, φF, cuspF⟩ := F
  dsimp only at h hex hall ⊢
  subst h
  obtain ⟨σ0, hσ0⟩ := hex
  have key : ∀ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)) P.n, ArtinGalois.Aut.Loc (ArtinGalois.PW.conjOf w) φF σ' →
      ∀ Φ' : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).W, deg Φ' = -1 →
      LocalCorrespondence.detOn (1 - c • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - c • (rr _ _ σ').ρ Φ') (rr _ _ σ').inertiaInvariantsKerMonodromy :=
    fun σ' hσ' Φ' hΦ' => by
      obtain ⟨τ, hd, ht⟩ := hall σ' hσ'
      exact (claimC hLLC hL σ τ σ' hd ht Vd hVd Φ hΦ Φ' hΦ' c).symm
  obtain ⟨Φ', hΦ'⟩ := (hLLC.2.1.1 (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w))).2.2
  unfold ArtinGalois.PW.roots
  dsimp only
  split_ifs with hs hs'
  · have hsr := hSat k P.n φF (ArtinGalois.PW.conjOf w) hs.choose cuspF hσ0.1 hs.choose_spec a ε rr hL
      (rr _ P.n σ0) ⟨σ0, hσ0, iso_refl' _⟩
    rw [← hsr.2 Φ' hΦ', ← ArtinGaloisProofs.i2.roots_restrict rfl (rr _ P.n σ0) (rr _ P.n σ0) (iso_refl' _) hsr.1 Φ' Φ' hΦ' hΦ'
      (ArtinGaloisProofs.e_e22.inv_st _ Φ')]
    rw [← detOn_prod' _ Φ' (ArtinGaloisProofs.e_e22.inv_st _ Φ') c]
    exact key σ0 hσ0 Φ' hΦ'
  · obtain ⟨hdΦ, ⟨a', ε', r', hL', σ'', hloc, hiso⟩, hst⟩ := hs'.choose_spec.choose_spec
    have e1 := key σ'' hloc _ hdΦ
    have e2 := iso_detOn hiso hs'.choose_spec.choose c
    have e3 := iso_detOn (hLLC.2.2.2.2.2.1 a ε rr a' ε' r' hL hL' _ P.n σ'') hs'.choose_spec.choose c
    have e4 := detOn_prod' _ _ hst c
    exact e1.trans (e3.symm.trans (e2.symm.trans e4))
  · exfalso
    exact hs' ⟨rr _ P.n σ0, Φ', hΦ', ⟨a, ε, rr, hL, σ0, hσ0, iso_refl' _⟩, ArtinGaloisProofs.e_e22.inv_st _ Φ'⟩

end ArtinGaloisProofs.DualFrobeniusRoots₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.DualRootsConditional.dualRootsB2_holds : ArtinGalois.AutomorphicHeckeAnalysis.DualRootsConditional.DualRootsB2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.DualRootsConditional.DualRootsB2 ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.DualRootsB
  intro hLLC hX2 hL2 hSL k _ _ π w a ε rr hL σ hσ Vd hVd Φ hΦ c
  obtain ⟨h, hex, hall⟩ := hSL k π w σ hσ
  exact ArtinGaloisProofs.DualFrobeniusRoots₂.main_aux hLLC (ArtinGalois.TopN3.nSatRec2_holds hX2 hL2) hL (ArtinGalois.PW.conjugateDualForm π).out.1 π.out.1 w σ h
    hex hall Vd hVd Φ hΦ c
