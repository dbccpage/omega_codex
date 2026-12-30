import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.UniquenessThroughGoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.QuotientIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.PointReduction
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.SeparationOfLimits
set_option autoImplicit false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem anchor_facts (hS : WeightRingProperties) (hI : AutomorphicInputs) {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hok : D.SatisfiesStandingConditions) (hanc : Anchor χ0 φ0) :
    IsOfFinOrder χ0.μ ∧ (∀ n, χ0.Lev n) ∧ ArtinGalois.Aut.Sph φ0 ∧
      ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0 := by
  obtain ⟨-, hold, hμ, hδ, -, htor⟩ := hanc
  exact ⟨hμ, fun n x => by rw [hδ, MonoidHom.one_apply], ArtinGaloisProofs.F8F_rec.sph_of_form hold.1,
    fun w hw _ => smallU hI.lev hok hold.1 htor w hw⟩

set_option maxHeartbeats 800000 in
theorem exists_familyThroughAnchor [CanP] (h : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (C : Cx D c H) (hcan : Canon C.loci) (hC : C.FamilyComplexHypotheses)
    (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (hok : D.SatisfiesStandingConditions) (hgal : D.IsGal) (hanc : Anchor χ0 φ0) (hoh : ContainsEigenvalues c χ0 φ0)
    (hico : ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) : ∃ 𝓕 : FamilyThroughAnchor C.loci φ0, 𝓕.χ0 = χ0 := by
  obtain ⟨-, -, hsph, hsm⟩ := anchor_facts hS hI hok hanc
  obtain ⟨Z, hP, -, -⟩ := h.f21 B D c H C hC hok hgal χ0 φ0 hanc hsph hoh hsm hico
  obtain ⟨-, hinj, hfin, -, x0, hx0, ⟨J, -, hne, hgood, -⟩, -⟩ := hP
  exact ⟨{ toCmp := Z
           can := hcan
           ok := ⟨hok, hgal⟩
           inj := hinj
           fin := hfin
           good := good_gen Z J x0 hne hgood
           χ0 := χ0
           anc := hanc
           ico := hico
           x0 := x0
           hx0 := hx0 }, rfl⟩

set_option maxHeartbeats 800000 in
theorem familyThroughAnchor_properties [CanP] (h : Up) (hI : AutomorphicInputs) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (C : Cx D c H) (hC : C.FamilyComplexHypotheses)
    (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor C.loci φ0) :
    IsFamilyThroughForm C 𝓕.χ0 φ0 𝓕.toCmp ∧ NormalisedFamilyProperties C 𝓕.toCmp ∧ 𝓕.toCmp.IsComp C.loci ∧ ContainsEigenvalues c 𝓕.χ0 φ0 ∧ C.Good (𝓕.x0.comp 𝓕.π) := by
  obtain ⟨hμ, hlev, hsph, hsm⟩ := anchor_facts hS hI 𝓕.ok.1 𝓕.anc
  obtain ⟨hpt, hint⟩ := 𝓕.hx0
  have hoh : ContainsEigenvalues c 𝓕.χ0 φ0 := coefficients_contain_values_of_old_point hS hμ 𝓕.anc.2.1 hlev hpt.2 fun t => hint _
  obtain ⟨Z, hP, hFk, -⟩ := h.f21 B D c H C hC 𝓕.ok.1 𝓕.ok.2 𝓕.χ0 φ0 𝓕.anc hsph hoh hsm 𝓕.ico
  obtain ⟨-, hinj, -, -, xZ, hxZ, ⟨J, -, hne, hgood, -⟩, -⟩ := id hP
  have he : xZ.comp Z.π = 𝓕.x0.comp 𝓕.π := lim_unique hxZ.1.2 hpt.2
  have hy : C.Good (xZ.comp Z.π) := (hgood _ xZ).2 hne
  obtain ⟨-, ⟨l, hls, hl⟩, -⟩ := hS B D c
  have hk := ker_eq_of_point l hl hC h.f64 hls Z 𝓕.toCmp hinj (good_gen Z J xZ hne hgood) 𝓕.inj 𝓕.good xZ 𝓕.x0 he hy
  obtain ⟨e, he1, he2⟩ := exists_iso Z 𝓕.toCmp hS hk
  exact ⟨isFamilyThroughForm_e Z 𝓕.toCmp e C 𝓕.χ0 φ0 he1 he2 hP, normalisedFamilyProperties_e Z 𝓕.toCmp e C he1 he2 hFk,
    isComp_of_good_genericPoint l hl hC h.f64 hls 𝓕.toCmp 𝓕.inj 𝓕.good, hoh, he ▸ hy⟩

theorem tt_finite [CanP] (hO : CoefficientRingProperties) (hS : WeightRingProperties) {C : Cx D c H} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0) :
    Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ IsIntegrallyClosed 𝓕.TT := by
  obtain ⟨hd, hn, hi, -⟩ := srRing (D := D) (c := c) hO hS
  haveI := hd
  haveI := hn
  haveI := hi
  haveI := 𝓕.fin
  haveI : CharZero (WeightDiamondIwasawaAlgebra D c) := (𝓕.x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)).charZero
  obtain ⟨h1, h2⟩ := closure_props (WeightDiamondIwasawaAlgebra D c) 𝓕.A 𝓕.inj
  haveI := h1
  refine ⟨?_, h2⟩
  let g : integralClosure 𝓕.A (FractionRing 𝓕.A) →ₐ[WeightDiamondIwasawaAlgebra D c] 𝓕.TT :=
    { toRingHom := RingHom.id (integralClosure 𝓕.A (FractionRing 𝓕.A))
      commutes' := fun r => IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)) r }
  exact Module.Finite.of_surjective g.toLinearMap fun x => ⟨x, rfl⟩

set_option maxHeartbeats 800000 in
theorem familyThroughAnchorTheorems_of_ringProperties [CanP] (h : Up) (hI : AutomorphicInputs) (hO : CoefficientRingProperties) (hS : WeightRingProperties) : FamilyThroughAnchorTheorems := by
  intro B D c H C hcan hC
  refine ⟨exists_familyThroughAnchor h hI hS C hcan hC, fun φ0 𝓕 => ?_⟩
  obtain ⟨hP, hFk, hcomp, hoh, hg0⟩ := familyThroughAnchor_properties h hI hO hS C hC φ0 𝓕
  obtain ⟨hfin, hclosed⟩ := tt_finite hO hS 𝓕
  obtain ⟨-, -, -, -, x0', -, ⟨J, -, -, hgood, -⟩, hsinf, happ, -⟩ := id hP
  obtain ⟨⟨-, 𝔪, hm, huniq, -, -⟩, hbij⟩ := id hFk
  have hloc : IsLocalRing 𝓕.TT := IsLocalRing.of_unique_max_ideal ⟨𝔪, hm, huniq⟩
  haveI := hfin
  haveI := hloc
  haveI := (srRing (D := D) (c := c) hO hS).2.2.2
  haveI : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := Algebra.IsIntegral.of_finite _ _
  have hlift : ∀ (L : Type) [Field L] (y : 𝓕.A →+* L), C.Good (y.comp 𝓕.π) →
      ∃! x : 𝓕.TT →+* L, x.comp (algebraMap _ _) = y := fun L _ y hy => by
    obtain ⟨a, ha, hne⟩ := (hgood L y).1 hy
    exact lift_unique y a hne (hbij J hgood a ha)
  have hle : ∀ χ (x : 𝓕.TT →+* Ql B.p), 𝓕.Cl χ x → ∀ a, ‖x a‖ ≤ 1 := fun χ x hx a =>
    int_le x (fun r => norm_weightRingEvaluation_le_one hx.2.1 hx.2.2 r) a (Algebra.IsIntegral.isIntegral a)
  have happr : ∀ χ (x : 𝓕.TT →+* Ql B.p), 𝓕.Cl χ x → ∃ Fs, 𝓕.Appr χ x Fs := fun χ x hx => by
    obtain ⟨Fs, hl, hinv⟩ := (happ χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) hx).1
    exact ⟨Fs, hx, hl, hinv.mono fun n hn => hn.2⟩
  refine ⟨hP, hFk, hcomp, hoh, hg0, hfin, hclosed, hloc, hlift, fun a ha => ?_, fun χ x a hx => ?_,
    fun t ht => zero_ae 𝓕.toCmp t ht, fun χ x Fs w hx hw => ?_, fun χ x x' hx hx' heq => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := ne_zero_of_ext (L := Ql B.p) a ha
    obtain ⟨χ, x, hx, hxu⟩ : ∃ χ x, 𝓕.toCmp.Cls C χ x ∧ x u ≠ 0 := by
      by_contra hno
      refine hu (Ideal.mem_bot.1 (hsinf ▸ ?_))
      rw [Submodule.mem_sInf]
      rintro P ⟨χ, x, hx, rfl⟩
      exact RingHom.mem_ker.2 (not_not.1 fun hh => hno ⟨χ, x, hx, hh⟩)
    obtain ⟨x1, hx1, -⟩ := hlift _ x hx.1
    subst hx1
    obtain ⟨Fs, hFs⟩ := happr χ x1 hx
    exact ⟨χ, x1, Fs, hFs, hu' x1 hxu⟩
  · exact ⟨hle χ x hx a, small_iff x (fun r => norm_weightRingEvaluation_le_one hx.2.1 hx.2.2 r)
      (fun r hr => norm_weightRingEvaluation_lt_one_of_not_isUnit hO hS hx.2.1 hx.2.2 r hr) a⟩
  · rw [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.map_map]
    exact ht_lim hO hx.2.1 hw
  · obtain ⟨Fs, -, hl, -⟩ := happr χ x hx
    obtain ⟨Fs', -, hl', -⟩ := happr χ x' hx'
    have e : x.comp 𝓕.πT = x'.comp 𝓕.πT := separate hO hS hl hl' (fun t => hle χ x hx _) (fun t => hle χ x' hx' _)
      fun w hw => by simpa [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.map_map] using heq w hw
    have e' : x'.comp (algebraMap 𝓕.A 𝓕.TT) = x.comp (algebraMap 𝓕.A 𝓕.TT) := RingHom.ext fun a => by
      obtain ⟨t, rfl⟩ := 𝓕.surj a
      exact (RingHom.congr_fun e t).symm
    exact (hlift _ (x.comp (algebraMap 𝓕.A 𝓕.TT)) hx.1).unique rfl e'

end ArtinGaloisProofs.AnchorFamilyExistence

theorem ArtinGalois.Fam.n_ApiFake_holds : ArtinGalois.Fam.FamilyThroughAnchorImplication :=
  fun h hI hO hS => ArtinGaloisProofs.AnchorFamilyExistence.familyThroughAnchorTheorems_of_ringProperties h hI hO hS
