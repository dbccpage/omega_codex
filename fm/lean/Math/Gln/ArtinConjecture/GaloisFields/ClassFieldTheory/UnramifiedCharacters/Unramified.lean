import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnramifiedCharacters.RamificationTower
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.RankOneCompatibility
import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
noncomputable section

theorem ArtinGalois.CharacterMultiplicity.xiUnr_holds : ArtinGalois.CharacterMultiplicity.XiUnr := by
  unfold ArtinGalois.CharacterMultiplicity.XiUnr
  intro a ε r hIsL F M L _ _ _ hM hL _ hGal ξ hξ hAE c hc u hu w e hwu _ g' hg'
  obtain ⟨n, pos, φ, cusp⟩ := ξ
  obtain ⟨hn, hS, -⟩ := hξ
  change n = 1 at hn
  subst hn
  have hC := (ArtinGaloisProofs.CompatibilityUnderTwist.compOne_of ArtinGalois.EJ.jLent_holds.1 a ε r hIsL M ⟨1, pos, φ, cusp⟩ c rfl hc).1 w g'
  obtain ⟨ck, hk, descentField1⟩ := ArtinGaloisProofs.F8B_hk2.cen_exists cusp
  have hG : (letI := ArtinGalois.alg hL; IsGalois M L) := by
    letI iFM := ArtinGalois.alg hM
    letI iML := ArtinGalois.alg hL
    letI iFL := ArtinGalois.alg (hM.trans hL)
    haveI : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact IsGalois.tower_top_of_isGalois F M L
  have ht : ‖((a (LocalCorrespondence.lf w) g' : (LocalCorrespondence.lf w).Kˣ) : w.adicCompletion M)‖ = 1 := by
    rw [(hIsL.1 (LocalCorrespondence.lf w)).2.1 g', hg', zpow_zero]
  obtain ⟨P, b, hb⟩ := ArtinGaloisProofs.xiUnr.unr_norm hL hG (ArtinGaloisProofs.xiUnr.ram_tower hM hL u hu w hwu) ht
  have htriv : (letI := ArtinGalois.alg hL; ck.comp (ArtinGaloisProofs.CharacterNormComposite.NN M L)) = 1 := by
    letI := ArtinGalois.alg hL
    haveI := hG
    exact ArtinGaloisProofs.xiUnr.triv_comp cusp hS hk descentField1 hAE
  have hct : ck (ArtinGalois.Fam.F8B_hk2.uF w (a (LocalCorrespondence.lf w) g')) = 1 := by
    letI := ArtinGalois.alg hL
    have e2 : (ck.comp (ArtinGaloisProofs.CharacterNormComposite.NN M L)) (ArtinGalois.Fam.F8B_hk2.uF P b) = 1 := by rw [htriv]; rfl
    rw [MonoidHom.comp_apply, ArtinGaloisProofs.xiUnr.norm_localIdele_eq_localIdele_localNorm] at e2
    rw [hb]
    exact e2
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h0
    push Not at h0
    exact cusp.ne (funext h0)
  have h3 := ArtinGaloisProofs.xiUnr.cen_right descentField1 w (a (LocalCorrespondence.lf w) g') g
  rw [hct] at h3
  have h4 : ((c.fin w).ρ g').det * φ g = 1 * φ g := by
    have h5 := (hC g).symm.trans h3
    simpa using h5
  have hdet : ((c.fin w).ρ g').det = 1 := mul_right_cancel₀ hg h4
  obtain ⟨hcn, -⟩ := hc
  exact ArtinGaloisProofs.xiUnr.mat_one hcn.symm _ hdet
