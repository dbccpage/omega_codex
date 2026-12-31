import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.AgreementAtLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointUniqueness
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointUniqueness
open DworkFamily.St (Ql)

theorem hidaFamilies_eventually_isomorphic : HidaFamiliesEventuallyIsomorphic := by
  intro _ hH _ _ _ _ _ _ B D c 𝔊 φ0 𝓕 b Z hZ Zn Zn' hC1 hC1' χ y Fs hy hc hc'
  obtain ⟨hUp, -, hS, -⟩ := hH
  obtain ⟨H, C, hGC, hC0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hGC
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  obtain ⟨d, hd⟩ := hC1
  obtain ⟨d', hd'⟩ := hC1'
  obtain ⟨-, hgood, hfin, hEv, ⟨g, hg, hglim⟩, -⟩ := hy
  have hO : LiesOverCharacter χ (y.comp (Z.bT.comp 𝓕.π)) :=
    ⟨y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)), hEv, fun s x hsx => by
      show y (Z.bT (𝓕.π (levelwiseAlgebraMap D c s))) = y (Z.bT (algebraMap _ _ x))
      rw [𝓕.compat s x hsx]⟩
  have hocc : ∀ᶠ n in NatHyperfilter₂, EvS χ n ((g n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
      C.OccursInDegree D.β ((g n).comp (prT D c n)) := by
    filter_upwards [hd, hc, hg] with n hn hcn hgn
    obtain ⟨yn, hyn, -⟩ := hcn
    have e1 := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hgn.1 hyn.2 hgn.2
    refine ⟨hgn.2.1, ?_⟩
    rw [← e1]
    exact occurs_of_hidaFamily_point C hC0 hUp.occurringPointsClosed₂ hUp.f64 f hf (Zn n) hn.1 yn
  have hgd := appr_good C hC0 hUp.f73 χ _ hgood hfin hO g hocc hglim
  filter_upwards [hd, hd', hc, hc', hg, hgd] with n hn hn' hcn hcn' hgn hgdn
  obtain ⟨yn, hyn, -⟩ := hcn
  obtain ⟨yn', hyn', -⟩ := hcn'
  have e1 := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hgn.1 hyn.2 hgn.2
  have e2 := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hgn.1 hyn'.2 hgn.2
  exact iso_n C hC0 hUp.f64 f hf (Zn n) (Zn' n) hn.1 hn'.1 _ yn yn' hyn.1 hyn'.1 (e1.trans e2.symm)
    (by rw [e1]; exact hgdn)

end ArtinGaloisProofs.PointUniqueness
