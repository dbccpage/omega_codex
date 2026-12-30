import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.IntegralPointLocalization
set_option autoImplicit false
open scoped nonZeroDivisors
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.f2_21k
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.normalisationOfNormalWhereEtale_holds : ArtinGalois.Fam.NormalisationOfNormalWhereEtale := by
  unfold ArtinGalois.Fam.NormalisationOfNormalWhereEtale
  intro _hApi hNor _h64
  unfold ArtinGalois.Fam.AnchorFamilyNormalisation
  intro B D c H C _hyp _ok _gal χ0 φ0 _anc _sph _oh _h1 _h2 Z hA
  obtain ⟨_hloc, hinj, hfin, -, x0, hx0, J0, hJ0p, ⟨a0, ha0J, hx0a⟩, hyp191, hyp190⟩ := hA
  have hnorm : ∀ a ∈ J0, IsIntegrallyClosed (Localization.Away a) := fun a ha =>
    hNor B D c Z.A hinj hfin a (hJ0p ha) (hyp190 a ha)
  refine ⟨?_, fun J hJ a ha => away_bij J0 hnorm a
    (le_radical (fun L _ y => C.Good (y.comp Z.π)) J J0 hJ hyp191 ha)⟩
  obtain ⟨hcnl, hdom, hic⟩ := sr_isCNL_isDomain_isIntegrallyClosed D c
  obtain ⟨hlocO, hfinO⟩ := o_facts c
  have : Module.Finite (WeightDiamondIwasawaAlgebra D c) Z.A := hfin
  have hch : CharZero (WeightDiamondIwasawaAlgebra D c) := RingHom.charZero (x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A))
  have hfinA := (ArtinGaloisProofs.AnchorFamilyExistence.closure_props (WeightDiamondIwasawaAlgebra D c) Z.A hinj).1
  have hcnlA : ArtinSoluble.CA.IsCNL (integralClosure Z.A (FractionRing Z.A)) :=
    ArtinSoluble.CA.isCNL_of_finite_of_isDomain (algebraMap (WeightDiamondIwasawaAlgebra D c) _) (RingHom.finite_algebraMap.2 hfinA)
  obtain ⟨Y⟩ := point_O c.Ep x0 hx0.2 a0 hx0a (away_bij J0 hnorm a0 (Ideal.le_radical ha0J))
  have hlA := hcnlA.isLocalRing
  refine ⟨hcnlA.isNoetherianRing, IsLocalRing.maximalIdeal _, IsLocalRing.maximalIdeal.isMaximal _,
    fun m hm => IsLocalRing.eq_maximalIdeal hm, hcnlA.isAdicComplete, fun a => ?_⟩
  exact residue_lift (O := c.O) Y ((algebraMap (WeightDiamondIwasawaAlgebra D c) _).comp (algebraMap c.O (WeightDiamondIwasawaAlgebra D c))) a
