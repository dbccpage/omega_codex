import Gln.ArtinConjecture.GaloisFields.FieldTheory.GaloisLayers.ChainOverCMField
set_option autoImplicit false
open DworkFamily.St NumberField
noncomputable section

theorem ArtinGalois.GaloisTowerLayers.layer_holds : ArtinGalois.GaloisTowerLayers.Layer := by
  unfold ArtinGalois.GaloisTowerLayers.Layer
  intro k k' L K hS _ _ F _ hc M'' _ hle hL
  have : FiniteDimensional ℚ L := hS.fin
  have : NumberField L := ⟨⟩
  have hk'L : k' ≤ L := hS.le2.trans hS.le3
  have hg := hS.gal2
  obtain ⟨-, h2, m, hm⟩ := hL
  have hk'M : k' ≤ M'' := le_sup_left.trans hle
  have hFM : F ≤ M'' := le_sup_right.trans hle
  have hMn : NumberField ↥(L ⊓ M'') := ArtinGaloisProofs.layerMult.numberField_of_le inf_le_left
  refine ⟨L ⊓ M'', hMn, ⟨le_inf hk'L hk'M, inf_le_left, m, ?_⟩, ?_⟩
  · exact ArtinGaloisProofs.layer.lcs_le (ArtinGaloisProofs.layer.gal_anti inf_le_right)
      (ArtinGaloisProofs.layerMult.gal_normal hk'L hg (le_inf hk'L hk'M) inf_le_left)
      (fun σ hσ => ArtinGaloisProofs.layer.decomp hk'L hg hk'M hσ) m (hm.trans (ArtinGaloisProofs.layer.gal_anti le_sup_left))
  · have e := ArtinGaloisProofs.layer.eq_sup hk'L hg hk'M hFM h2
    have hkM : k ≤ L ⊓ M'' := le_inf (hS.le1.trans hk'L) (hS.le1.trans hk'M)
    have hch := ArtinGaloisProofs.layer.chain hkM hc
    rwa [← e] at hch
