import Mathlib
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianExtensionFromGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.HenselianDiscreteSubextension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaFieldDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaFieldResidueSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.InertiaFixedField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfIntegralExtension
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianHomSchemeHilbertPieces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionsRankTensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.ResidueUniversallyClosedDiscreteValuationCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.FieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.LocalIsomorphismInvariance
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicSquareStabilizerRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.VeryAmpleVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.CechCohomology.JacobianAffineCoverCardinality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerFiniteOfEulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivialCommRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianFibreSectionsOfVeryAmple
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
section
open IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms

theorem surj_of_local {A K : Type} [CommRing A] [IsDomain A] [ValuationRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] (V : ValuationSubring K) (ι : A →+* V) [IsLocalHom ι]
    (hι : ∀ a, ((ι a : V) : K) = algebraMap A K a) : Function.Surjective ι := by
  rintro ⟨x, hx⟩
  rcases ValuationRing.isInteger_or_isInteger A x with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, Subtype.ext ((hι r).trans hr)⟩
  · by_cases h0 : x = 0
    · exact ⟨0, Subtype.ext (by rw [map_zero]; exact h0.symm)⟩
    have hu : IsUnit r := by
      apply isUnit_of_map_unit ι
      have e1 : ((ι r : V) : K) * x = 1 := by rw [hι, hr, inv_mul_cancel₀ h0]
      exact IsUnit.of_mul_eq_one (⟨x, hx⟩ : V) (Subtype.ext e1)
    obtain ⟨s, hs⟩ := hu.exists_right_inv
    refine ⟨s, Subtype.ext ?_⟩
    have : algebraMap A K r * algebraMap A K s = 1 := by rw [← map_mul, hs, map_one]
    rw [hr] at this
    exact (hι s).trans ((inv_mul_eq_one₀ h0).1 this).symm

theorem isDiscreteValuationRing_of_natCast_mem_nonunits {F : Type} [Field F] [NumberField F] (V : ValuationSubring F) (q : ℕ)
    (hq : q ≠ 0) (hV : (q : F) ∈ V.nonunits) : IsDiscreteValuationRing V := by
  have hint : ∀ x : 𝓞 F, algebraMap (𝓞 F) F x ∈ V.toSubring := by
    intro x
    have hi : IsIntegral ℤ (algebraMap (𝓞 F) F x) := RingOfIntegers.isIntegral_coe x
    have h2 : IsIntegral V (algebraMap (𝓞 F) F x) := hi.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    rw [← hy]; exact y.2
  let ρ : 𝓞 F →+* V := (algebraMap (𝓞 F) F).codRestrict V.toSubring hint
  have hρ : ∀ x, ((ρ x : V) : F) = algebraMap (𝓞 F) F x := fun _ => rfl
  let Q : Ideal (𝓞 F) := (maximalIdeal V).comap ρ
  have hQp : Q.IsPrime := Ideal.comap_isPrime ρ (maximalIdeal V)
  have hQ0 : Q ≠ ⊥ := by
    intro h
    have hm : (q : 𝓞 F) ∈ Q := by
      show ρ (q : 𝓞 F) ∈ maximalIdeal V
      rw [ValuationSubring.valuation_lt_one_iff, hρ, map_natCast]
      exact (ValuationSubring.mem_nonunits_iff _).1 hV
    rw [h, Ideal.mem_bot] at hm
    exact hq (by exact_mod_cast hm)
  let A := Localization.AtPrime Q
  have hdvr : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) hQ0 A
  have hu : ∀ y : Q.primeCompl, IsUnit (ρ y) := fun y => by
    by_contra h
    exact y.2 ((mem_maximalIdeal _).2 h)
  let ψ : A →+* V := IsLocalization.lift hu
  have hψ : ∀ x, ψ (algebraMap (𝓞 F) A x) = ρ x := fun x => IsLocalization.lift_eq hu x
  let _ : Algebra A F := (V.subtype.comp ψ).toAlgebra
  have : IsScalarTower (𝓞 F) A F := IsScalarTower.of_algebraMap_eq fun x => by
    show _ = ((ψ (algebraMap (𝓞 F) A x) : V) : F)
    rw [hψ]; rfl
  have : IsFractionRing A F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl A F
  have hloc : IsLocalHom ψ := ⟨fun a ha => by
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl a
    have e : ψ (IsLocalization.mk' A x s) * ρ s = ρ x := by
      rw [← hψ, ← hψ, ← map_mul, IsLocalization.mk'_spec]
    have hx : IsUnit (ρ x) := e ▸ ha.mul (hu s)
    rw [IsLocalization.AtPrime.isUnit_mk'_iff A Q]
    intro hxQ
    exact (mem_maximalIdeal _).1 hxQ hx⟩
  have hs := surj_of_local V ψ (fun _ => rfl)
  have hinj : Function.Injective ψ := fun a b hab =>
    IsFractionRing.injective A F (congrArg (fun v : V => (v : F)) hab)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ψ ⟨hinj, hs⟩)

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity
open AbS

def HomDescendsToDvrField : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (g g' : ℕ) (X : AbS O g) (Y : AbS O g') (XΩ : AbS Ω g) (YΩ : AbS Ω g') (gX : XΩ.A ⟶ X.A)
  (gY : YΩ.A ⟶ Y.A), IsBC (algebraMap O Ω) X XΩ gX → IsBC (algebraMap O Ω) Y YΩ gY → ∀ u : Hom XΩ YΩ,
  ∃ (O' : Subring Ω) (_ : IsDiscreteValuationRing O') (ι' : O →+* O') (_ : O' ≤ 𝒪.toSubring),
    (∀ x : O', IsUnit x ↔ 𝒪.valuation x = 1) ∧ O'.subtype.comp ι' = algebraMap O Ω ∧
    ∃ (L : Type) (_ : Field L) (_ : Algebra O' L) (_ : IsFractionRing O' L) (j : L →+* Ω),
      j.comp (algebraMap O' L) = O'.subtype ∧
      ∀ (XL : AbS L g) (YL : AbS L g') (aX : XL.A ⟶ X.A) (aY : YL.A ⟶ Y.A) (bX : XΩ.A ⟶ XL.A)
        (bY : YΩ.A ⟶ YL.A), IsBC ((algebraMap O' L).comp ι') X XL aX →
        IsBC ((algebraMap O' L).comp ι') Y YL aY → IsBC j XL XΩ bX → IsBC j YL YΩ bY →
        bX ≫ aX = gX → bY ≫ aY = gY → ∃ uL : Hom XL YL, Hom.m u ≫ bY = bX ≫ Hom.m uL

def NeronHomExtendsOverDvr : Prop := ∀ (O' L : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field L]
  [Algebra O' L] [IsFractionRing O' L] (g g' : ℕ) (X' : AbS O' g) (Y' : AbS O' g') (XL : AbS L g)
  (YL : AbS L g') (cX : XL.A ⟶ X'.A) (cY : YL.A ⟶ Y'.A), IsBC (algebraMap O' L) X' XL cX →
  IsBC (algebraMap O' L) Y' YL cY → ∀ uL : Hom XL YL, ∃ u' : Hom X' Y', Hom.m uL ≫ cY = cX ≫ Hom.m u'

theorem exists_intermediate_baseChange {O' L Ω : Type} [CommRing O'] [Field L] [Field Ω] (α : O' →+* L) (j : L →+* Ω) {g : ℕ}
    (X' : AbS O' g) (XΩ : AbS Ω g) (k : XΩ.A ⟶ X'.A) (hk : IsBC (j.comp α) X' XΩ k) (hBC : AbelianSchemeBaseChangeExists) :
    ∃ (XL : AbS L g) (c : XL.A ⟶ X'.A) (b : XΩ.A ⟶ XL.A), IsBC α X' XL c ∧ IsBC j XL XΩ b ∧ b ≫ c = k := by
  obtain ⟨XL, c, hc⟩ := hBC O' L α g X'
  have w : k ≫ X'.f = (XΩ.f ≫ spm j) ≫ spm α := by rw [hk.pb.w, Category.assoc, ← specMap_comp₂₉]
  refine ⟨XL, c, hc.pb.lift k (XΩ.f ≫ spm j) w, hc, ?_, hc.pb.lift_fst _ _ _⟩
  exact IsBC.cancel _ hc hk (hc.pb.lift_fst _ _ _) (hc.pb.lift_snd _ _ _)

theorem HomExt_of (hD : HomDescendsToDvrField) (hN : NeronHomExtendsOverDvr) (hBC : AbelianSchemeBaseChangeExists) : HomExt := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hι g g' X Y XΩ YΩ gX gY hX hY u
  obtain ⟨O', hO', ι', hle, hunit, hcomp, L, _, _, _, j, hj, hdesc⟩ :=
    hD O Ω 𝒪 ι hι g g' X Y XΩ YΩ gX gY hX hY u
  refine ⟨O', hO', ι', hle, hunit, hcomp, ?_⟩
  intro X' Y' hX' hY' kX kY bcX bcY bcXΩ bcYΩ ekX ekY
  rw [← hj] at bcXΩ bcYΩ
  obtain ⟨XL, cX, bX, hcX, hbX, ebX⟩ := exists_intermediate_baseChange (algebraMap O' L) j X' XΩ kX bcXΩ hBC
  obtain ⟨YL, cY, bY, hcY, hbY, ebY⟩ := exists_intermediate_baseChange (algebraMap O' L) j Y' YΩ kY bcYΩ hBC
  obtain ⟨uL, huL⟩ := hdesc XL YL (cX ≫ hX') (cY ≫ hY') bX bY (IsBC.comp' bcX hcX) (IsBC.comp' bcY hcY) hbX hbY
    (by rw [← Category.assoc, ebX, ekX]) (by rw [← Category.assoc, ebY, ekY])
  obtain ⟨u', hu'⟩ := hN O' L g g' X' Y' XL YL cX cY hcX hcY uL
  refine ⟨u', ?_⟩
  rw [← ebY, ← ebX, ← Category.assoc, huL, Category.assoc, hu', Category.assoc]

end UnitaryShimuraModels.AbelianSchemeRigidity
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity
open AbS

section
variable {O' L : Type} [CommRing O'] [Field L] [Algebra O' L] {g g' : ℕ}

def gI {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    RelativeGroupLaw.genericFibreScheme L X'.f ⟶ XL.A := hc.pb.isoPullback.inv
def gH {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    XL.A ⟶ RelativeGroupLaw.genericFibreScheme L X'.f := hc.pb.isoPullback.hom
theorem genericFibreToBaseChange_fst {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    gI hc ≫ cX = pullback.fst X'.f (specGenericFibreInclusion O' L) := hc.pb.isoPullback_inv_fst
theorem genericFibreToBaseChange_snd {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    gI hc ≫ XL.f = RelativeGroupLaw.genericFibreStr L X'.f := hc.pb.isoPullback_inv_snd
theorem gH_fst {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    gH hc ≫ pullback.fst X'.f (specGenericFibreInclusion O' L) = cX := hc.pb.isoPullback_hom_fst
theorem gH_snd {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    gH hc ≫ RelativeGroupLaw.genericFibreStr L X'.f = XL.f := hc.pb.isoPullback_hom_snd
theorem genericFibre_hom_inv_id {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    gH hc ≫ gI hc = 𝟙 _ := hc.pb.isoPullback.hom_inv_id
theorem genericFibre_inv_hom_id {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX) :
    gI hc ≫ gH hc = 𝟙 _ := hc.pb.isoPullback.inv_hom_id

theorem gen_mul {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hc : IsBC (algebraMap O' L) X' XL cX)
    {S : SmallScheme₄} (s : S ⟶ Sp L)
    (x y : SchemeHomOver s (RelativeGroupLaw.genericFibreStr L X'.f)) :
    ((X'.L.genericFibre L).mul s x y).1 ≫ gI hc =
      (XL.L.mul s ⟨x.1 ≫ gI hc, by rw [Category.assoc, genericFibreToBaseChange_snd hc]; exact x.2⟩
        ⟨y.1 ≫ gI hc, by rw [Category.assoc, genericFibreToBaseChange_snd hc]; exact y.2⟩).1 := by
  apply hc.pb.hom_ext
  · rw [Category.assoc, genericFibreToBaseChange_fst hc]
    refine Eq.trans ?_ (hc.add s _ _).symm
    rw [RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
    exact mul_congr' X'.L rfl _ _ _ _ (by show _ = (x.1 ≫ gI hc) ≫ cX; rw [Category.assoc, genericFibreToBaseChange_fst hc]; rfl)
      (by show _ = (y.1 ≫ gI hc) ≫ cX; rw [Category.assoc, genericFibreToBaseChange_fst hc]; rfl)
  · calc _ = ((X'.L.genericFibre L).mul s x y).1 ≫ RelativeGroupLaw.genericFibreStr L X'.f := by
          rw [Category.assoc, genericFibreToBaseChange_snd hc]
      _ = s := ((X'.L.genericFibre L).mul s x y).2
      _ = _ := (XL.L.mul _ _ _).2.symm

def genericFibreHom₂ {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hcX : IsBC (algebraMap O' L) X' XL cX)
    {Y' : AbS O' g'} {YL : AbS L g'} {cY : YL.A ⟶ Y'.A} (hcY : IsBC (algebraMap O' L) Y' YL cY)
    (uL : Hom XL YL) :
    SchemeHomOver (RelativeGroupLaw.genericFibreStr L X'.f) (RelativeGroupLaw.genericFibreStr L Y'.f) :=
  ⟨gI hcX ≫ Hom.m uL ≫ gH hcY, by rw [Category.assoc, Category.assoc, gH_snd hcY, Hom.over, genericFibreToBaseChange_snd hcX]⟩

theorem genericFibreHom_mul {X' : AbS O' g} {XL : AbS L g} {cX : XL.A ⟶ X'.A} (hcX : IsBC (algebraMap O' L) X' XL cX)
    {Y' : AbS O' g'} {YL : AbS L g'} {cY : YL.A ⟶ Y'.A} (hcY : IsBC (algebraMap O' L) Y' YL cY)
    (uL : Hom XL YL) {S : SmallScheme₄} (s : S ⟶ Sp L)
    (x y : SchemeHomOver s (RelativeGroupLaw.genericFibreStr L X'.f)) :
    NeronModelInfra.schemeHomOverComp ((X'.L.genericFibre L).mul s x y) (genericFibreHom₂ hcX hcY uL) =
      (Y'.L.genericFibre L).mul s (NeronModelInfra.schemeHomOverComp x (genericFibreHom₂ hcX hcY uL))
        (NeronModelInfra.schemeHomOverComp y (genericFibreHom₂ hcX hcY uL)) := by
  apply Subtype.ext
  let xt : XL.Pt s := ⟨x.1 ≫ gI hcX, by rw [Category.assoc, genericFibreToBaseChange_snd hcX]; exact x.2⟩
  let yt : XL.Pt s := ⟨y.1 ≫ gI hcX, by rw [Category.assoc, genericFibreToBaseChange_snd hcX]; exact y.2⟩
  have e1 : ((X'.L.genericFibre L).mul s x y).1 ≫ gI hcX = (XL.L.mul s xt yt).1 := gen_mul hcX s x y
  have e2 := gen_mul hcY s (NeronModelInfra.schemeHomOverComp x (genericFibreHom₂ hcX hcY uL))
    (NeronModelInfra.schemeHomOverComp y (genericFibreHom₂ hcX hcY uL))
  have hu := congrArg Subtype.val (uL.2 s xt yt)
  have e3 : ((Y'.L.genericFibre L).mul s (NeronModelInfra.schemeHomOverComp x (genericFibreHom₂ hcX hcY uL))
      (NeronModelInfra.schemeHomOverComp y (genericFibreHom₂ hcX hcY uL))).1 =
      (((Y'.L.genericFibre L).mul s (NeronModelInfra.schemeHomOverComp x (genericFibreHom₂ hcX hcY uL))
      (NeronModelInfra.schemeHomOverComp y (genericFibreHom₂ hcX hcY uL))).1 ≫ gI hcY) ≫ gH hcY := by
    rw [Category.assoc, genericFibre_inv_hom_id, Category.comp_id]
  show ((X'.L.genericFibre L).mul s x y).1 ≫ gI hcX ≫ Hom.m uL ≫ gH hcY = _
  rw [← Category.assoc ((X'.L.genericFibre L).mul s x y).1 (gI hcX), e1]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ gH hcY) hu).trans ?_
  rw [e3, e2]
  exact congrArg (· ≫ gH hcY) (mul_congr' YL.L rfl _ _ _ _
    (by show (x.1 ≫ gI hcX) ≫ Hom.m uL = (x.1 ≫ gI hcX ≫ Hom.m uL ≫ gH hcY) ≫ gI hcY
        simp only [Category.assoc, genericFibre_hom_inv_id, Category.comp_id])
    (by show (y.1 ≫ gI hcX) ≫ Hom.m uL = (y.1 ≫ gI hcX ≫ Hom.m uL ≫ gH hcY) ≫ gI hcY
        simp only [Category.assoc, genericFibre_hom_inv_id, Category.comp_id]))
end

theorem neron_homExtendsOverDvr_holds : NeronHomExtendsOverDvr := by
  intro O' L _ _ _ _ _ _ g g' X' Y' XL YL cX cY hcX hcY uL
  have := X'.bundle.smooth
  obtain ⟨φ, ⟨hres, hhom⟩, -⟩ := AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre
    O' L Y'.bundle Y'.L X'.L (genericFibreHom₂ hcX hcY uL) (fun s x y => genericFibreHom_mul hcX hcY uL s x y)
  refine ⟨⟨φ, fun t x y => Subtype.ext (congrArg Subtype.val (hhom t x y))⟩, ?_⟩
  have h1 := congrArg Subtype.val hres
  show Hom.m uL ≫ cY = cX ≫ φ.1
  calc Hom.m uL ≫ cY = gH hcX ≫ (gI hcX ≫ Hom.m uL ≫ gH hcY) ≫
        pullback.fst Y'.f (specGenericFibreInclusion O' L) := by
        simp only [Category.assoc, gH_fst hcY]
        rw [← Category.assoc (gH hcX), genericFibre_hom_inv_id, Category.id_comp]
    _ = gH hcX ≫ (genericFibreRestrict O' L Y'.f X'.f φ).1 ≫
        pullback.fst Y'.f (specGenericFibreInclusion O' L) := by rw [h1]; rfl
    _ = cX ≫ φ.1 := by
        simp only [genericFibreRestrict, pullback.lift_fst]
        rw [← Category.assoc, gH_fst hcX]

end UnitaryShimuraModels.AbelianSchemeRigidity

namespace UnitaryShimuraModels
theorem AbelianSchemeRigidity.HomExt_of_desc (hD : AbelianSchemeRigidity.HomDescendsToDvrField) (hBC : AbelianSchemeBaseChangeExists) : HomExt :=
  AbelianSchemeRigidity.HomExt_of hD AbelianSchemeRigidity.neron_homExtendsOverDvr_holds hBC
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity
open AbS

def FgSubalgebraInDvrFractionField : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (T : Subalgebra O Ω), T.FG →
  ∃ (O' : Subring Ω) (_ : IsDiscreteValuationRing O') (ι' : O →+* O') (_ : O' ≤ 𝒪.toSubring),
    (∀ x : O', IsUnit x ↔ 𝒪.valuation x = 1) ∧ O'.subtype.comp ι' = algebraMap O Ω ∧
    ∃ (L : Type) (_ : Field L) (_ : Algebra O' L) (_ : IsFractionRing O' L) (j : L →+* Ω) (jT : T →+* L),
      j.comp (algebraMap O' L) = O'.subtype ∧ j.comp jT = T.val.toRingHom

theorem homDescendsToDvrField_of (hV : FgSubalgebraInDvrFractionField) : HomDescendsToDvrField := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hι g g' X Y XΩ YΩ gX gY hX hY u
  have := X.bundle.proper
  have := Y.bundle.smooth
  obtain ⟨T, hT, -, g₀, hg₀, hq⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation X.f Y.f
      (hX.pb.isoPullback.inv ≫ Hom.m u ≫ hY.pb.isoPullback.hom)
      (by rw [Category.assoc, Category.assoc, hY.pb.isoPullback_hom_snd, Hom.over,
        hX.pb.isoPullback_inv_snd]) ∅
  obtain ⟨O', hO', ι', hle, hunit, hcomp, L, iF, iA, iFr, j, jT, hj, hjT⟩ := hV O Ω 𝒪 ι hι T hT
  refine ⟨O', hO', ι', hle, hunit, hcomp, L, iF, iA, iFr, j, hj, ?_⟩
  intro XL YL aX aY bX bY hXL hYL hbX hbY ebX ebY
  have e : (algebraMap O' L).comp ι' = jT.comp (algebraMap O T) := by
    ext a
    apply j.injective
    have h1 := congrArg (fun φ : O →+* Ω => φ a) hcomp
    have h2 := congrArg (fun φ : T →+* Ω => φ (algebraMap O T a)) hjT
    have h3 := congrArg (fun φ : O' →+* Ω => φ (ι' a)) hj
    simp only [RingHom.coe_comp, Function.comp_apply] at h1 h2 h3 ⊢
    rw [h3, h2, h1]; rfl
  rw [e] at hXL hYL
  have hrel := descendedMorphism_rel hX hY u hjT hXL hYL hbX hbY ebX ebY g₀ hg₀ hq
  exact ⟨⟨⟨descendedMorphism hXL hYL g₀ hg₀, descendedMorphism_snd hXL hYL g₀ hg₀⟩,
    isHom_descend j hbX hbY ⟨descendedMorphism hXL hYL g₀ hg₀, descendedMorphism_snd hXL hYL g₀ hg₀⟩ u hrel⟩, hrel⟩

end UnitaryShimuraModels.AbelianSchemeRigidity

namespace UnitaryShimuraModels
theorem AbelianSchemeRigidity.HomExt_of_val (hV : AbelianSchemeRigidity.FgSubalgebraInDvrFractionField) (hBC : AbelianSchemeBaseChangeExists) : HomExt :=
  AbelianSchemeRigidity.HomExt_of_desc (AbelianSchemeRigidity.homDescendsToDvrField_of hV) hBC
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity

def FgSubalgebraInDvrSubfield : Prop := ∀ (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
  (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι], 𝒪.subtype.comp ι = algebraMap O Ω →
  ∀ (T : Subalgebra O Ω), T.FG →
  ∃ F : Subfield Ω, (T : Set Ω) ⊆ F ∧ IsDiscreteValuationRing ↥(𝒪.toSubring ⊓ F.toSubring)

theorem fracRing {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) (F : Subfield Ω) :
    letI : Algebra ↥(𝒪.toSubring ⊓ F.toSubring) F :=
      ((𝒪.toSubring ⊓ F.toSubring).subtype.codRestrict F (fun x => (Subring.mem_inf.mp x.2).2)).toAlgebra
    IsFractionRing ↥(𝒪.toSubring ⊓ F.toSubring) F := by
  let _ : Algebra ↥(𝒪.toSubring ⊓ F.toSubring) F :=
    ((𝒪.toSubring ⊓ F.toSubring).subtype.codRestrict F (fun x => (Subring.mem_inf.mp x.2).2)).toAlgebra
  have inj : ∀ a b : ↥(𝒪.toSubring ⊓ F.toSubring), algebraMap _ F a = algebraMap _ F b → a = b :=
    fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  exact {
    map_units := fun y => by
      refine IsUnit.mk0 _ (fun h0 => nonZeroDivisors.coe_ne_zero y ?_)
      exact inj _ 0 (h0.trans (map_zero _).symm)
    surj := fun z => by
      rcases 𝒪.mem_or_inv_mem (z : Ω) with hz | hz
      · refine ⟨(⟨z, Subring.mem_inf.mpr ⟨hz, z.2⟩⟩, 1), ?_⟩
        simp only [OneMemClass.coe_one, map_one, mul_one]; rfl
      · by_cases h0 : (z : Ω) = 0
        · refine ⟨(0, 1), ?_⟩
          simp only [OneMemClass.coe_one, map_one, mul_one, map_zero]
          exact Subtype.ext h0
        · refine ⟨(1, ⟨⟨(z : Ω)⁻¹, Subring.mem_inf.mpr ⟨hz, F.inv_mem z.2⟩⟩,
            mem_nonZeroDivisors_of_ne_zero (fun h => h0 (inv_eq_zero.mp (congrArg Subtype.val h)))⟩), ?_⟩
          apply Subtype.ext
          show (z : Ω) * (z : Ω)⁻¹ = 1
          exact mul_inv_cancel₀ h0
    exists_of_eq := fun {a b} h => ⟨1, by rw [inj a b h]⟩ }

theorem fgSubalgebraInDvrFractionField_of (hD : FgSubalgebraInDvrSubfield) : FgSubalgebraInDvrFractionField := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hι T hT
  obtain ⟨F, hTF, hdvr⟩ := hD O Ω 𝒪 ι hι T hT
  set O' := 𝒪.toSubring ⊓ F.toSubring
  let _ : Algebra O' F := (O'.subtype.codRestrict F (fun x => (Subring.mem_inf.mp x.2).2)).toAlgebra
  have hfr : IsFractionRing O' F := fracRing 𝒪 F
  have hmem : ∀ a : O, algebraMap O Ω a ∈ O' := fun a => Subring.mem_inf.mpr
    ⟨by rw [← hι]; exact (ι a).2, hTF (T.algebraMap_mem a)⟩
  refine ⟨O', hdvr, (algebraMap O Ω).codRestrict O' hmem, inf_le_left, ?_, rfl, F, inferInstance,
    inferInstance, hfr, F.subtype, (T.val.toRingHom).codRestrict F (fun x => hTF x.2),
    rfl, rfl⟩
  intro x
  constructor
  · intro hx
    have hx' : IsUnit (Subring.inclusion (inf_le_left : O' ≤ 𝒪.toSubring) x) := hx.map _
    exact (ValuationSubring.valuation_eq_one_iff 𝒪 ⟨x, (Subring.mem_inf.mp x.2).1⟩).mp hx'
  · intro hv
    have h0 : (x : Ω) ≠ 0 := fun h => by simp [h] at hv
    have hi : (x : Ω)⁻¹ ∈ O' := Subring.mem_inf.mpr
      ⟨𝒪.mem_of_valuation_le_one _ (by rw [map_inv₀, hv, inv_one]), F.inv_mem (Subring.mem_inf.mp x.2).2⟩
    exact IsUnit.of_mul_eq_one (b := ⟨_, hi⟩) (Subtype.ext (mul_inv_cancel₀ h0))

end UnitaryShimuraModels.AbelianSchemeRigidity

namespace UnitaryShimuraModels
theorem AbelianSchemeRigidity.homExt_of_fgSubalgebraInDvrSubfield (hD : AbelianSchemeRigidity.FgSubalgebraInDvrSubfield) (hBC : AbelianSchemeBaseChangeExists) : HomExt :=
  AbelianSchemeRigidity.HomExt_of_val (AbelianSchemeRigidity.fgSubalgebraInDvrFractionField_of hD) hBC
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels.AbelianSchemeRigidity

theorem ne_top_of_local {O Ω : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
    [Algebra O Ω] [FaithfulSMul O Ω] (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι]
    (hι : 𝒪.subtype.comp ι = algebraMap O Ω) : 𝒪 ≠ ⊤ := by
  intro htop
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h0 : algebraMap O Ω ϖ ≠ 0 := fun h =>
    hϖ.ne_zero ((FaithfulSMul.algebraMap_injective O Ω) (h.trans (map_zero _).symm))
  have hmem : (algebraMap O Ω ϖ)⁻¹ ∈ 𝒪 := by rw [htop]; trivial
  have hu : IsUnit (ι ϖ) := by
    refine IsUnit.of_mul_eq_one (b := ⟨_, hmem⟩) (Subtype.ext ?_)
    have := congrArg (fun φ : O →+* Ω => φ ϖ) hι
    simp only [RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype] at this
    show (ι ϖ : Ω) * (algebraMap O Ω ϖ)⁻¹ = 1
    rw [this]; exact mul_inv_cancel₀ h0
  exact hϖ.not_isUnit (isUnit_of_map_unit ι ϖ hu)

theorem isDiscreteValuationRing_inf_of_comap {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (𝒪 : ValuationSubring Ω)
    (Kh : IntermediateField K Ω) (h : IsDiscreteValuationRing ↥(𝒪.comap (algebraMap Kh Ω))) :
    IsDiscreteValuationRing ↥(𝒪.toSubring ⊓ Kh.toSubfield.toSubring) := by
  let e : ↥(𝒪.comap (algebraMap Kh Ω)) ≃+* ↥(𝒪.toSubring ⊓ Kh.toSubfield.toSubring) :=
    { toFun := fun x => ⟨(x.1 : Ω), Subring.mem_inf.mpr ⟨x.2, x.1.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Subring.mem_inf.mp y.2).2⟩, (Subring.mem_inf.mp y.2).1⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e

def DvrIntersectionTheorem : Prop := ∀ {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω), (∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A) → A ≠ ⊤ →
    ∀ (K' : IntermediateField K Ω) [FiniteDimensional K ↥K'],
    ∃ Kh : IntermediateField K Ω, K' ≤ Kh ∧
      (∀ σ : Ω ≃ₐ[K] Ω, σ ∈ A.decompositionSubgroup K → (∀ x : Ω, x ∈ K' → σ x = x) →
        ∀ x : Ω, x ∈ Kh → σ x = x) ∧
      IsDiscreteValuationRing ↥(A.comap (algebraMap ↥Kh Ω)) ∧
      HenselianLocalRing ↥(A.comap (algebraMap ↥Kh Ω))

theorem fgSubalgebraInDvrSubfield_of (hF : DvrIntersectionTheorem) : FgSubalgebraInDvrSubfield := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hι T hT
  let _ : Algebra (FractionRing O) Ω := FractionRing.liftAlgebra O Ω
  have : IsScalarTower O (FractionRing O) Ω := inferInstance
  have : Algebra.IsAlgebraic (FractionRing O) Ω :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective O (FractionRing O))
  have : IsAlgClosure (FractionRing O) Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨s, hs⟩ := hT
  let K' := IntermediateField.adjoin (FractionRing O) (s : Set Ω)
  have : FiniteDimensional (FractionRing O) K' := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hA : ∀ r : O, algebraMap (FractionRing O) Ω (algebraMap O (FractionRing O) r) ∈ 𝒪 := by
    intro r; rw [← IsScalarTower.algebraMap_apply, ← hι]; exact (ι r).2
  obtain ⟨Kh, hle, -, hdvr, -⟩ :=
    hF 𝒪 hA (ne_top_of_local 𝒪 ι hι) K'
  refine ⟨Kh.toSubfield, ?_, isDiscreteValuationRing_inf_of_comap 𝒪 Kh hdvr⟩
  rw [← hs]
  intro x hx
  refine Algebra.adjoin_le (S := Kh.toSubalgebra.restrictScalars O) ?_ hx
  intro y hy
  exact hle (IntermediateField.subset_adjoin _ _ hy)

end UnitaryShimuraModels.AbelianSchemeRigidity


end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem homExt_of_bcEx (hBC : AbelianSchemeBaseChangeExists) : HomExt :=
  AbelianSchemeRigidity.homExt_of_fgSubalgebraInDvrSubfield (AbelianSchemeRigidity.fgSubalgebraInDvrSubfield_of (fun A hA hAtop K' _ =>
    ValuationSubring.exists_intermediateField_le_isDiscreteValuationRing_henselianLocalRing_comap_of_finiteDimensional
      A hA hAtop K')) hBC

end UnitaryShimuraModels
end
end
section
open IsLocalRing NumberField
open scoped Pointwise
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms

theorem mem_inertia_iff {K L : Type} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)
    (τ : L ≃ₐ[K] L) : τ ∈ A.inertiaSubgroupIn K ↔
      (∀ x, τ x ∈ A ↔ x ∈ A) ∧ ∀ x ∈ A, τ x - x ∈ A.nonunits := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hst : (d : L ≃ₐ[K] L) • A = A := d.2
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · have h := ValuationSubring.smul_mem_pointwise_smul_iff (g := (d : L ≃ₐ[K] L)) (S := A) (x := x)
      rw [hst] at h
      exact h
    · have h1 : d • residue A ⟨x, hx⟩ = residue A ⟨x, hx⟩ :=
        DFunLike.congr_fun (MonoidHom.mem_ker.1 hd) _
      rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at h1
      exact (ValuationSubring.mem_nonunits_iff _).2 ((ValuationSubring.valuation_lt_one_iff _ _).1 h1)
  · rintro ⟨h1, h2⟩
    have hd : τ ∈ A.decompositionSubgroup K := by
      rw [MulAction.mem_stabilizer_iff]
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h1 (τ⁻¹ • x)]
      have : τ (τ⁻¹ • x) = x := τ.apply_symm_apply x
      rw [this]
    refine ⟨⟨τ, hd⟩, MonoidHom.mem_ker.mpr (RingEquiv.ext fun r => ?_), rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective r
    show (⟨τ, hd⟩ : A.decompositionSubgroup K) • residue A a = residue A a
    rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact (ValuationSubring.mem_nonunits_iff _).1 (h2 a a.2)

abbrev Qb : Type := AlgebraicClosure ℚ

theorem inertiaField_valuationSubring_spec (q : ℕ) [Fact q.Prime] (P : ValuationSubring Qb) (hP : P.LiesOverPrime q)
    (F : IntermediateField ℚ Qb) [FiniteDimensional ℚ F] :
    IsDiscreteValuationRing ↥(P.toSubring ⊓
      (IntermediateField.fixedField (P.inertiaSubgroupIn F)).toSubfield.toSubring) ∧
    HenselianLocalRing ↥(P.toSubring ⊓
      (IntermediateField.fixedField (P.inertiaSubgroupIn F)).toSubfield.toSubring) ∧
    ∀ a ∈ P, ∃ c ∈ IntermediateField.fixedField (P.inertiaSubgroupIn F), c ∈ P ∧ a - c ∈ P.nonunits := by
  have : NumberField F := { }
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  let V : ValuationSubring F := P.comap (algebraMap F Qb)
  have hV : (q : F) ∈ V.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or]
    right
    intro h
    have h' : algebraMap F Qb (q : F)⁻¹ ∈ P := h
    rw [map_inv₀, map_natCast] at h'
    exact ((ValuationSubring.mem_nonunits_iff_or _).1 hP).elim (fun h0 => hq0 (by exact_mod_cast h0))
      (fun h1 => h1 h')
  have hd : IsDiscreteValuationRing V := isDiscreteValuationRing_of_natCast_mem_nonunits V q hq0 hV
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  refine ⟨AbelianSchemeRigidity.isDiscreteValuationRing_inf_of_comap P _ (ValuationSubring.isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn_of_irreducible
    F P q hP ϖ.1 ϖ.2 hϖ).1,
    ValuationSubring.henselianLocalRing_inf_fixedField_of_le_inertiaSubgroupIn P _ le_rfl, fun a ha => ?_⟩
  obtain ⟨c, hc, hcP, h, hm⟩ := ValuationSubring.exists_mem_fixedField_inertiaSubgroupIn_sub_mem_nonunits
    F P q hP a ha
  exact ⟨c, hc, hcP, (ValuationSubring.mem_nonunits_iff _).2 ((ValuationSubring.valuation_lt_one_iff _ _).1 hm)⟩

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms
end
end
section
open IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms

theorem hens_of_equiv {A B : Type} [CommRing A] [CommRing B] [HenselianLocalRing A] (e : A ≃+* B) :
    HenselianLocalRing B := by
  have : IsLocalRing B := e.isLocalRing
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨fun x => by
    obtain ⟨r, rfl⟩ := e.surjective x
    exact isIntegral_algebraMap (R := A) (A := B) (x := r)⟩
  exact HenselianLocalRing.of_isIntegral_of_isLocalRing (R := A)

def IsInertiaElement₂ {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) (σ : Ω ≃+* Ω) : Prop :=
  (∀ x, σ x ∈ 𝒪 ↔ x ∈ 𝒪) ∧ ∀ x ∈ 𝒪, 𝒪.valuation (σ x - x) < 1

theorem nu_iff {Ω L : Type} [Field Ω] [Field L] (e : Ω ≃+* L) (𝒪 : ValuationSubring Ω) (w : L) :
    w ∈ (𝒪.comap (e.symm : L →+* Ω)).nonunits ↔ e.symm w ∈ 𝒪.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap]
  simp only [RingHom.coe_coe, map_inv₀, map_eq_zero_iff _ e.symm.injective]

theorem val1 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (halg : ∀ x : Ω, IsAlgebraic ℚ x)
    (𝒪 : ValuationSubring Ω) (q : ℕ) [Fact q.Prime] (hq : (q : Ω) ∈ 𝒪.nonunits) (S : Finset Ω) :
    ∃ O₂ : Subring Ω, IsDiscreteValuationRing O₂ ∧ HenselianLocalRing O₂ ∧ O₂ ≤ 𝒪.toSubring ∧
      (∀ a ∈ 𝒪, ∃ c ∈ O₂, 𝒪.valuation (a - c) < 1) ∧
      (∀ σ : Ω ≃+* Ω, IsInertiaElement₂ 𝒪 σ → (∀ x ∈ S, σ x = x) → ∀ x ∈ O₂, σ x = x) ∧
      ∀ y ∈ 𝒪, (∀ σ : Ω ≃+* Ω, IsInertiaElement₂ 𝒪 σ → (∀ x ∈ S, σ x = x) → σ y = y) → y ∈ O₂ := by
  classical
  have : Algebra.IsAlgebraic ℚ Ω := ⟨halg⟩
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  have hAb : Algebra.IsAlgebraic ℚ Qb := by
    have h := AlgebraicClosure.isAlgebraic ℚ
    convert h
    all_goals rfl
  have : IsAlgClosure ℚ Qb := ⟨inferInstance, hAb⟩
  let e : Ω ≃+* Qb := (IsAlgClosure.equiv ℚ Ω Qb).toRingEquiv
  let P : ValuationSubring Qb := 𝒪.comap (e.symm : Qb →+* Ω)
  have hmemP : ∀ x, x ∈ P ↔ e.symm x ∈ 𝒪 := fun x => Iff.rfl
  have hP : P.LiesOverPrime q := by
    show (q : Qb) ∈ P.nonunits
    rw [nu_iff, map_natCast]; exact hq
  let F : IntermediateField ℚ Qb := IntermediateField.adjoin ℚ ((S.image e : Finset Qb) : Set Qb)
  have hF : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  obtain ⟨h1, h2, h3⟩ := inertiaField_valuationSubring_spec q P hP F
  let T := IntermediateField.fixedField (P.inertiaSubgroupIn F)
  let Ob : Subring Qb := P.toSubring ⊓ T.toSubfield.toSubring
  let O₂ : Subring Ω := Ob.comap (e : Ω →+* Qb)
  have hO₂ : ∀ y, y ∈ O₂ ↔ e y ∈ P ∧ e y ∈ T := fun y => Subring.mem_inf
  let e₂ : Ob ≃+* O₂ :=
    { toFun := fun x => ⟨e.symm x.1, by
        show e (e.symm x.1) ∈ Ob
        rw [e.apply_symm_apply]; exact x.2⟩
      invFun := fun y => ⟨e y.1, y.2⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun y => Subtype.ext (e.symm_apply_apply _)
      map_mul' := fun a b => Subtype.ext (map_mul e.symm _ _)
      map_add' := fun a b => Subtype.ext (map_add e.symm _ _) }
  have hS : ∀ x ∈ S, e x ∈ F := fun x hx =>
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem e hx))
  have toI : ∀ σ : Ω ≃+* Ω, IsInertiaElement₂ 𝒪 σ → (∀ x ∈ S, σ x = x) → ∀ y, σ y = y ∨ True → ∃ τ : Qb ≃ₐ[F] Qb,
      τ ∈ P.inertiaSubgroupIn F ∧ ∀ z, τ (e z) = e (σ z) := by
    intro σ hσ hSσ _ _
    let τ₀ : Qb ≃+* Qb := (e.symm.trans σ).trans e
    have hτ₀ : ∀ z, τ₀ (e z) = e (σ z) := fun z => by
      show e (σ (e.symm (e z))) = _
      rw [e.symm_apply_apply]
    have hfix : ∀ x (hx : x ∈ F), τ₀ x = x := by
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        rw [hτ₀, hSσ z hz]
      | algebraMap x => exact map_ratCast τ₀ x ▸ rfl
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let τ : Qb ≃ₐ[F] Qb := AlgEquiv.ofRingEquiv (f := τ₀) (fun x => hfix _ x.2)
    refine ⟨τ, (mem_inertia_iff P τ).2 ⟨fun x => ?_, fun x hx => ?_⟩, hτ₀⟩
    · obtain ⟨z, rfl⟩ := e.surjective x
      show τ₀ (e z) ∈ P ↔ _
      rw [hτ₀, hmemP, hmemP, e.symm_apply_apply, e.symm_apply_apply]
      exact hσ.1 z
    · obtain ⟨z, rfl⟩ := e.surjective x
      show τ₀ (e z) - e z ∈ P.nonunits
      rw [hτ₀, nu_iff, map_sub, e.symm_apply_apply, e.symm_apply_apply]
      refine (ValuationSubring.mem_nonunits_iff _).2 (hσ.2 z ?_)
      have := (hmemP _).1 hx
      rwa [e.symm_apply_apply] at this
  refine ⟨O₂, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e₂.symm.symm, ?_, ?_, ?_, ?_, ?_⟩
  · have : HenselianLocalRing Ob := h2
    exact hens_of_equiv e₂
  · intro y hy
    have := ((hO₂ y).1 hy).1
    have h := (hmemP _).1 this
    rwa [e.symm_apply_apply] at h
  · intro a ha
    have haP : e a ∈ P := by rw [hmemP, e.symm_apply_apply]; exact ha
    obtain ⟨c, hcT, hcP, hn⟩ := h3 _ haP
    refine ⟨e.symm c, (hO₂ _).2 (by rw [e.apply_symm_apply]; exact ⟨hcP, hcT⟩), ?_⟩
    rw [nu_iff, map_sub, e.symm_apply_apply] at hn
    exact (ValuationSubring.mem_nonunits_iff _).1 hn
  · intro σ hσ hSσ x hx
    obtain ⟨τ, hτ, hτe⟩ := toI σ hσ hSσ x (Or.inr trivial)
    have h4 : τ (e x) = e x := (IntermediateField.mem_fixedField_iff _ _).1 ((hO₂ x).1 hx).2 τ hτ
    rw [hτe] at h4
    exact e.injective h4
  · intro y hy hfix
    refine (hO₂ y).2 ⟨by rw [hmemP, e.symm_apply_apply]; exact hy,
      (IntermediateField.mem_fixedField_iff _ _).2 fun τ hτ => ?_⟩
    obtain ⟨i1, i2⟩ := (mem_inertia_iff P τ).1 hτ
    let σ : Ω ≃+* Ω := (e.trans τ.toRingEquiv).trans e.symm
    have hσe : ∀ z, e (σ z) = τ (e z) := fun z => e.apply_symm_apply _
    have hσ : IsInertiaElement₂ 𝒪 σ := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · have := i1 (e x)
        rw [hmemP, hmemP, e.symm_apply_apply] at this
        exact this
      · have hx' : e x ∈ P := by rw [hmemP, e.symm_apply_apply]; exact hx
        have := i2 _ hx'
        rw [nu_iff, map_sub, e.symm_apply_apply] at this
        exact (ValuationSubring.mem_nonunits_iff _).1 this
    have hSσ : ∀ x ∈ S, σ x = x := fun x hx => e.injective (by
      rw [hσe]; exact τ.commutes ⟨e x, hS x hx⟩)
    have := hfix σ hσ hSσ
    rw [← hσe, this]

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels.Md
open AbS Cl
variable {R : Type} [CommRing R] {g d : ℕ}
def hh {k : Type} [Field k] (X : AbS k g) (L : X.A.Modules) (α : End X) : ℕ :=
  Scheme.Modules.geomFibreH0Finrank X.f (L ⊗ pb (em α) L) k (RingHom.id k)
theorem geomFibreH0Finrank_baseChange_eq {k : Type} [Field k] {X : AbS R g} {X' : AbS k g} {φ : R →+* k} {gA : X'.A ⟶ X.A}
    (hb : IsBC φ X X' gA) {L : X.A.Modules} {L' : X'.A.Modules} (hL : Inv L) (hL' : Inv L')
    (h : pbc gA (cl L hL) - cl L' hL' ∈ Loc X'.f) (α : End X') (K : Type) [Field K] (sk : k →+* K) :
    Scheme.Modules.geomFibreH0Finrank (pullback.snd X.f (spm φ))
      (pb (pullback.fst X.f (spm φ)) L ⊗ pb (toF hb α) L) K sk = hh X' L' α := by
  have := X'.bundle.proper
  have hM := inv_tensor (invertible_pullback (pullback.fst X.f (spm φ)) hL) (invertible_pullback (toF hb α) hL)
  have hM' := inv_tensor hL' (invertible_pullback (em α) hL')
  have hp : IsPullback hb.pb.isoPullback.hom X'.f (pullback.snd X.f (spm φ)) (spm (RingHom.id k)) := by
    rw [specMap_ringHom_id₆]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  rw [hh, ← Scheme.Modules.geomFibreH0Finrank_comp_eq X'.f _ hM' k K (RingHom.id k) sk, RingHom.comp_id]
  refine ((Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ _ _ _ hp _ _ (Iso.refl _) K sk).symm).trans
    (Scheme.Modules.geomFibreH0Finrank_eq_of_locIsoOnBase _ ?_ K sk)
  rw [locIso_iff _ (invertible_pullback _ hM) hM', cl_pullback₂ _ hM, cl_tensor (invertible_pullback _ hL) (invertible_pullback _ hL),
    cl_tensor hL' (invertible_pullback _ hL'), cl_pullback₂ _ hL, cl_pullback₂ _ hL, cl_pullback₂ _ hL', map_add, picPullback_comp, picPullback_comp,
    hb.pb.isoPullback_hom_fst, toF, Iso.hom_inv_id_assoc, ← picPullback_comp, add_sub_add_comm, ← map_sub]
  exact add_mem h (picPullback_mem_loc_of_mem_loc _ _ (𝟙 _) ((Hom.over _).trans (Category.comp_id _).symm) h)
theorem end_rep (bh : HomBaseChange) (Y : Sys (Sp R) g d) : ∃ (H : SmallScheme₄) (π : H ⟶ Sp R) (r : Rep (EndomorphismFunctor bh Y) π),
    IsSeparated π ∧ LocallyOfFiniteType π ∧ FormallyUnramified π ∧
    ∀ e : ℕ, ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ π) ∧
      ∀ (k : Type) [Field k] (s : Sp k ⟶ Sp R) (α : End (Y.X s)), hh _ (Y.L s) α = e →
        Set.range (r.pt α).base ⊆ U := by
  let X := Y.X (𝟙 _)
  obtain ⟨H, π, pt, hnat, hsurj, hinj, hsep, hlft, -, hfu, hpieces⟩ :=
    RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
      R X.f X.f X.L X.L X.comm X.comm X.bundle X.bundle _ (Y.inv _) (Y.va _) _ (Y.inv _) (Y.va _)
  have cg : ∀ (T : Type) [CommRing T] (s) (F F') (h h'), F = F' → (pt T s F h).1 = (pt T s F' h').1 := by
    rintro T _ s F _ h h' rfl; rfl
  refine ⟨H, π, ⟨fun {T _ s} α => (pt T _ (toF (Y.b0 s) α) (endOnPullback_comp_structureMap _ α)).1, fun α => ?_,
    fun {T T' _ _} ψ s s' h α => ?_, fun {T _ s} α β h => ?_, fun {T _ s} z hz => ?_⟩, hsep, hlft, hfu, fun e => ?_⟩
  · exact (pt _ _ _ _).2.trans (specMap_ringHomOfSpec _)
  · rw [← hnat T T' ψ _ (spm (rm s')) (by rw [specMap_ringHomOfSpec, specMap_ringHomOfSpec, h])]
    exact cg _ _ _ _ _ _ (endOnPullback_naturality bh _ _ _ (Y.g0_comp ψ h) α _)
  · exact endOnPullback_injective _ (hinj T _ _ _ _ _ (isHomOnPullback_endOnPullback _ α) (isHomOnPullback_endOnPullback _ β) (Subtype.ext h))
  · obtain ⟨F, hF, hh, e⟩ := hsurj T (spm (rm s)) ⟨z, hz.trans (specMap_ringHomOfSpec s).symm⟩
    obtain ⟨α, rfl⟩ := exists_endOnPullback_eq (Y.b0 s) F hF hh
    exact ⟨α, congrArg Subtype.val e⟩
  · obtain ⟨U, hUc, hUqc, hU⟩ := hpieces (Polynomial.C (e : ℚ) * Polynomial.X ^ g)
    refine ⟨U, hUc, hUqc, fun k _ s α he => (hU k _ _ _ (isHomOnPullback_endOnPullback (Y.b0 s) α)).2 fun K _ _ sk => ⟨1, fun n hn => ?_⟩⟩
    rw [RelativeGroupLaw.geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections
      R X.f X.f X.L X.L X.comm X.comm X.bundle X.bundle _ (Y.inv _) (Y.va _) _ (Y.inv _) (Y.va _) g X.dim k _ _ (endOnPullback_comp_structureMap (Y.b0 s) α)
      (isHomOnPullback_endOnPullback (Y.b0 s) α) K sk n hn]
    erw [geomFibreH0Finrank_baseChange_eq (Y.b0 s) (Y.inv _) (Y.inv _) (Y.localIso _ _) α K sk]
    rw [he]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul,
      Nat.cast_pow]
    ring
def Rep.opn {S Z : SmallScheme₄} {G : Fn S} {ζ : Z ⟶ S} (r : Rep G ζ) (U : Z.Opens) (hP) :
    Rep (G.sub (fun a => Set.range (r.pt a).base ⊆ U) hP) (U.ι ≫ ζ) where
  pt a := IsOpenImmersion.lift U.ι (r.pt a.1) (by rw [Scheme.Opens.range_ι]; exact a.2)
  ovr a := by rw [IsOpenImmersion.lift_fac_assoc, r.ovr]
  nat ψ _ _ h a := by
    rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]; exact r.nat ψ h _
  inj a a' h := Subtype.ext (r.inj _ _ (by simpa only [IsOpenImmersion.lift_fac] using congrArg (· ≫ U.ι) h))
  surj z hz := by
    obtain ⟨a, ha⟩ := r.surj (z ≫ U.ι) (by rw [Category.assoc, hz])
    refine ⟨⟨a, ?_⟩, by rw [← cancel_mono U.ι, IsOpenImmersion.lift_fac, ha]⟩
    change Set.range _ ⊆ _
    rw [ha]; rintro _ ⟨q, rfl⟩; exact (z.base q).2
theorem end_fin (bh : HomBaseChange) [Algebra.FiniteType ℤ R] (Y : Sys (Sp R) g d) (e : ℕ) :
    (∀ {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) (α β : End (Y.X s)), IsClosedCondition T fun _ _ ψ =>
      bcE bh (Y.bc ψ (rfl : spm ψ ≫ s = _)) α = bcE bh (Y.bc ψ (rfl : spm ψ ≫ s = _)) β) ∧
    ∃ (P : ∀ {T : Type} [CommRing T] {s : Sp T ⟶ Sp R}, (EndomorphismFunctor bh Y).obj s → Prop) (hP : _),
      FinRep ((EndomorphismFunctor bh Y).sub P hP) ∧ ∀ {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) (α : End (Y.X s)),
        (∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : T →+* k),
          hh _ (Y.L _) (bcE bh (Y.bc ψ (rfl : spm ψ ≫ s = _)) α) ≤ e) → P α := by
  obtain ⟨H, π, r, hsep, hlft, hfu, hU⟩ := end_rep bh Y
  choose U hc hq hU using hU
  refine ⟨fun s α β => (IsClosedCondition.eq π (r.pt α) (r.pt β) (by rw [r.ovr, r.ovr])).congr fun S _ ψ => ?_, ?_⟩
  · rw [← r.nat ψ rfl, ← r.nat ψ rfl]
    exact ⟨fun h => congrArg r.pt h, r.inj _ _⟩
  let V : H.Opens := ⨆ i : Fin (e + 1), U i
  have hVc : IsClosed (V : Set H) := by
    simp only [V, TopologicalSpace.Opens.coe_iSup]; exact isClosed_iUnion_of_finite fun i => hc i
  have hVq : QuasiCompact (V.ι ≫ π) := by
    rw [quasiCompact_iff_compactSpace]
    refine isCompact_iff_compactSpace.1 (show IsCompact (V : Set H) from ?_)
    simp only [V, TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i => isCompact_iff_compactSpace.2 ((quasiCompact_iff_compactSpace _).1 (hq i))
  have huc : UniversallyClosed (V.ι ≫ π) := by
    refine universallyClosed_of_forall_isDiscreteValuationRing_finite_residueField_hasLift _ fun S _ _ => ?_
    have w : (S.i₁ ≫ V.ι) ≫ π = spm (algebraMap S.R S.K) ≫ S.i₂ := by rw [Category.assoc]; exact S.commSq.w
    obtain ⟨α', hα'⟩ := r.surj _ w
    have hb := Y.bc (algebraMap S.R S.K) (x := S.i₂) rfl
    obtain ⟨α, hα⟩ := AbelianSchemeRigidity.neron_homExtendsOverDvr_holds S.R S.K g g _ _ _ _ _ _ hb hb α'
    have e1 : spm (algebraMap S.R S.K) ≫ r.pt (x := S.i₂) α = S.i₁ ≫ V.ι := by
      rw [← r.nat _ rfl, ← hα']; congr 1
      exact end_ext hb ((endBaseChange_comp bh hb α).trans hα.symm)
    have hr : Set.range (r.pt (x := S.i₂) α).base ⊆ Set.range V.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      let q0 : Sp S.K := (⊥ : PrimeSpectrum S.K)
      have h0 : (r.pt (x := S.i₂) α).base ((spm (algebraMap S.R S.K)).base q0) ∈ (V : Set H) := by
        rw [← Scheme.Hom.comp_apply, e1]; exact (S.i₁.base q0).2
      have hs : (spm (algebraMap S.R S.K)).base q0 ⤳ q := by
        refine (PrimeSpectrum.le_iff_specializes _ _).1 fun a ha => ?_
        have : a = 0 := IsFractionRing.injective S.R S.K (ha.trans (map_zero _).symm)
        rw [this]; exact zero_mem _
      exact (hs.map (r.pt (x := S.i₂) α).continuous).mem_closed hVc h0
    refine ⟨⟨⟨IsOpenImmersion.lift V.ι _ hr, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac, e1]
    · rw [IsOpenImmersion.lift_fac_assoc, r.ovr]
  have hfin : IsFinite (V.ι ≫ π) := by
    generalize hζ : V.ι ≫ π = ζ at huc
    have hlft : LocallyOfFiniteType ζ := by rw [← hζ]; infer_instance
    have hfu : FormallyUnramified ζ := by rw [← hζ]; exact MorphismProperty.comp_mem _ _ _ inferInstance hfu
    have : IsSeparated ζ := by rw [← hζ]; infer_instance
    have : IsProper ζ := {}
    have : LocallyQuasiFinite ζ := by
      rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
      intro U V e
      have h1 := (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)).mp hlft U V e
      have h2 := (HasRingHomProperty.iff_appLE (P := @FormallyUnramified)).mp hfu U V e
      algebraize [(ζ.appLE U V e).hom]
      rw [show (ζ.appLE (↑U) (↑V) e).hom = algebraMap _ _ from rfl, RingHom.quasiFinite_algebraMap]
      infer_instance
    exact IsFinite.of_isProper_of_locallyQuasiFinite ζ
  refine ⟨fun a => Set.range (r.pt a).base ⊆ V, fun ψ _ _ h a ha => ?_, ⟨_, _, hfin, ⟨r.opn V _⟩⟩,
    fun {T _} s α h => ?_⟩
  · change Set.range _ ⊆ _
    rw [r.nat]; rintro _ ⟨q, rfl⟩; exact ha ⟨_, rfl⟩
  · rintro _ ⟨q, rfl⟩
    let k := AlgebraicClosure q.asIdeal.ResidueField
    let ψ : T →+* k := (algebraMap _ k).comp (algebraMap T q.asIdeal.ResidueField)
    have h1 := hU _ k _ _ (rfl : hh _ (Y.L _) (bcE bh (Y.bc ψ (rfl : spm ψ ≫ s = _)) α) = _)
      ⟨(⊥ : PrimeSpectrum k), rfl⟩
    have h2 : (spm ψ).base (⊥ : PrimeSpectrum k) = q := by
      apply PrimeSpectrum.ext; ext a
      change ψ a = 0 ↔ _
      simp [ψ, Ideal.algebraMap_residueField_eq_zero]
    erw [r.nat ψ rfl α] at h1
    rw [Scheme.Hom.comp_apply, h2] at h1
    exact (le_iSup (fun i : Fin (e + 1) => U i) ⟨_, Nat.lt_succ_of_le (h k ψ)⟩) h1
end UnitaryShimuraModels.Md
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels.Md
open AbS Cl
variable {k : Type} [Field k] {g : ℕ}
theorem finrank_le {Z Z' : SmallScheme₄} (a' : Z' ⟶ Sp k) [IsFinite a'] (y : Z ⟶ Z') [IsClosedImmersion y] (p : Sp k) :
    (y ≫ a').finrank p ≤ a'.finrank p := by
  have : IsAffine Z' := isAffine_of_isAffineHom a'
  have : IsAffine Z := isAffine_of_isAffineHom y
  obtain ⟨B, _, ⟨e⟩⟩ := aff_iso Z
  obtain ⟨B', _, ⟨e'⟩⟩ := aff_iso Z'
  obtain ⟨α, hα⟩ := exists_specMap_eq (e'.hom ≫ a')
  obtain ⟨β, hβ⟩ := exists_specMap_eq (e.hom ≫ y ≫ e'.inv)
  have hs : Function.Surjective β := by
    have : IsClosedImmersion (spm β) := by rw [hβ]; infer_instance
    exact IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd
      RingHom.surjective_respectsIso (CommRingCat.ofHom β) |>.1 this
  have hf : α.Finite := by
    have : IsFinite (spm α) := by rw [hα]; infer_instance
    exact (IsFinite.SpecMap_iff _).1 this
  have e1 : e.hom ≫ y ≫ a' = spm (β.comp α) := by rw [specMap_ringHom_comp₂, hα, hβ]; simp
  rw [← Scheme.Hom.finrank_comp_left_of_isIso e.hom, ← Scheme.Hom.finrank_comp_left_of_isIso e'.hom, e1, ← hα]
  let _ := α.toAlgebra
  let _ := (β.comp α).toAlgebra
  have : Module.Finite k B' := hf
  let l : B' →ₐ[k] B := ⟨β, fun _ => rfl⟩
  have : Module.Finite k B := Module.Finite.of_surjective l.toLinearMap hs
  have h1 := Scheme.Hom.finrank_SpecMap_algebraMap k B p
  have h2 := Scheme.Hom.finrank_SpecMap_algebraMap k B' p
  rw [Module.rankAtStalk_eq_finrank_of_free] at h1 h2
  exact h1.trans_le ((LinearMap.finrank_le_finrank_of_surjective (f := l.toLinearMap) hs).trans_eq h2.symm)
theorem smoothOfRelativeDimension_structureMap (X : AbS k g) : SmoothOfRelativeDimension g X.f := by
  have := X.bundle.smooth
  exact X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim
variable [IsAlgClosed k] (X : AbS k g) (𝒰 : X.A.OrderedAffineCover)
abbrev chi (M : X.A.Modules) : ℤ := (OModulePresheaf.ofModules X.f M).eulerChar 𝒰
theorem chi_le {M M' : X.A.Modules} (hM : Inv M) (hM' : Inv M') (h0 : chi X 𝒰 M ≠ 0) (h0' : chi X 𝒰 M' ≠ 0)
    (h : ∀ (T : SmallScheme₄) (t : T ⟶ Sp k) (x : X.Pt t), (∀ (T' : SmallScheme₄) (ψ : T' ⟶ T) (y : X.Pt (ψ ≫ t)),
      bil (cl M hM) y (Pt.res X ψ rfl x) = 0) → ∀ y, bil (cl M' hM') y x = 0) :
    chi X 𝒰 M ^ 2 ≤ chi X 𝒰 M' ^ 2 := by
  have := smoothOfRelativeDimension_structureMap X
  obtain ⟨K, κ, hκ, hf, hK⟩ := X.L.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
    k X.bundle M hM 𝒰 h0
  obtain ⟨K', κ', hκ', hf', hK'⟩ :=
    X.L.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero k X.bundle M' hM' 𝒰 h0'
  rw [AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero k X.f X.L X.comm
    X.bundle g 𝒰 M hM κ hκ hf fun _ _ t x => hK t x,
    AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero k X.f X.L X.comm
    X.bundle g 𝒰 M' hM' κ' hκ' hf' fun _ _ t x => hK' t x]
  have : IsAffine K := isAffine_of_isAffineHom (κ ≫ X.f)
  obtain ⟨B, _, ⟨e⟩⟩ := aff_iso K
  let x : X.Pt (e.hom ≫ κ ≫ X.f) := ⟨e.hom ≫ κ, Category.assoc _ _ _⟩
  have h1 := (memKernel_iff hM x).1
    ((Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit_of_commRing k X.f X.L M hM
      B _ x).1 ((hK _ x).1 ⟨e.hom, rfl⟩))
  obtain ⟨y, hy⟩ := (hK' _ x).2
    ((Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit_of_commRing k X.f X.L M' hM'
      B _ x).2 ((memKernel_iff hM' x).2 fun T ψ => h _ _ _ fun T' ψ' z => by
        have := h1 T' (ψ' ≫ ψ) ⟨z.1, z.2.trans (Category.assoc _ _ _).symm⟩
        have k := picPullback_bil_eq_bil_res (𝟙 T') (t' := ψ' ≫ ψ ≫ e.hom ≫ κ ≫ X.f) (by simp) (cl M hM)
          (⟨z.1, z.2.trans (Category.assoc _ _ _).symm⟩ : X.Pt ((ψ' ≫ ψ) ≫ e.hom ≫ κ ≫ X.f))
          (Pt.res X (ψ' ≫ ψ) rfl x)
        rw [this, map_zero] at k
        refine Eq.trans ?_ k.symm
        congr 1 <;> apply Subtype.ext <;> simp))
  have e1 : κ = (e.inv ≫ y) ≫ κ' := by rw [Category.assoc, hy]; simp [x]
  have : IsClosedImmersion ((e.inv ≫ y) ≫ κ') := e1 ▸ hκ
  have : IsClosedImmersion (e.inv ≫ y) := IsClosedImmersion.of_comp _ κ'
  rw [e1, Category.assoc]
  exact_mod_cast finrank_le (κ' ≫ X.f) (e.inv ≫ y) _
theorem eulerChar_eq_geomFibreH0Finrank {M : X.A.Modules} (hM : Inv M) (hv : Scheme.Modules.ClosedImmersionBySections M X.f) :
    chi X 𝒰 M = Scheme.Modules.geomFibreH0Finrank X.f M k (RingHom.id k) := by
  have := X.bundle.proper
  rw [Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k X.f _ hM]
  exact (OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc X.f _ _ (Iso.refl _) 𝒰
    fun i => Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed k X.f X.L X.bundle _ hM hv
      𝒰 i).symm
theorem eulerChar_tensorPower {M : X.A.Modules} (hM : Inv M) (n : ℕ) : chi X 𝒰 (tp M n) = chi X 𝒰 M * n ^ g := by
  have := smoothOfRelativeDimension_structureMap X
  obtain ⟨c, hc⟩ := AbelianSchemePropertyBundle.exists_forall_eulerChar_tensorPow_eq_mul_pow k X.f X.L X.comm
    X.bundle g 𝒰 M hM
  simp only [tensorPow_eq] at hc
  have h1 : chi X 𝒰 M = c := by
    have := hc 1
    rw [Nat.cast_one, one_pow, mul_one] at this
    exact (OModulePresheaf.eulerChar_ofModules_eq_of_iso X.f _ _ (λ_ M).symm 𝒰).trans this
  rw [h1]; exact hc n
theorem ex_mul {O : Type} [Ring O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {γ : O} (h : γ ≠ 0) :
    ∃ (β : O) (N : ℕ), 0 < N ∧ β * γ = N := by
  have hi : Function.Injective (LinearMap.mulRight ℤ γ) := mul_left_injective₀ h
  have := Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hi)
  have h1 := card_nsmul_eq_zero' (x := (LinearMap.range (LinearMap.mulRight ℤ γ)).mkQ 1)
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨β, hβ⟩ := h1
  exact ⟨β, _, Nat.card_pos, by simpa using hβ⟩
theorem bound {O : Type} [Ring O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (hg : 0 < g)
    (d : ℕ) (b : O) : ∃ C : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (X : AbS k g) (L : X.A.Modules) (hL : Inv L)
      (ι : O →+* End X), Scheme.Modules.ClosedImmersionBySections L X.f →
      Scheme.Modules.geomFibreH0Finrank X.f L k (RingHom.id k) = d → IsRosatiFamily ι (cl L hL) → hh X L (ι b) ≤ C := by
  have key : ∀ (k : Type) [Field k] [IsAlgClosed k] (X : AbS k g) (L : X.A.Modules) (hL : Inv L)
      (ι : O →+* End X), Scheme.Modules.ClosedImmersionBySections L X.f →
      Scheme.Modules.geomFibreH0Finrank X.f L k (RingHom.id k) = d → IsRosatiFamily ι (cl L hL) →
      (∀ β (N : ℕ), 0 < N → β * (1 + star b * b) = N → hh X L (ι b) ≤ d * N ^ g) ∧ 1 + star b * b ≠ 0 := by
    intro k _ _ X L hL ι hv hd hr
    have := smoothOfRelativeDimension_structureMap X
    obtain ⟨𝒰, -⟩ := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq k X.f X.bundle g
    have hM := inv_tensor hL (invertible_pullback (em (ι b)) hL)
    have hCI : Scheme.Modules.ClosedImmersionBySections (L ⊗ pb (em (ι b)) L) X.f := by
      obtain ⟨N, 𝔓, -⟩ := id hv
      obtain ⟨𝔓', -, -⟩ :=
        Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq (em (ι b)) 𝔓
      exact hv.tensor_of_projPresentation_monoidalV2 (Hom.over (End.h (ι b)) ▸ 𝔓')
    have c1 : chi X 𝒰 _ = hh X L (ι b) := eulerChar_eq_geomFibreH0Finrank X 𝒰 hM hCI
    have p1 : 0 < hh X L (ι b) := X.bundle.geomFibreH0Finrank_pos_of_closedImmersionBySections _ _ hM hCI k _
    have p2 : 0 < d := hd ▸ X.bundle.geomFibreH0Finrank_pos_of_closedImmersionBySections _ _ hL hv k _
    have c2 : ∀ n, chi X 𝒰 (tp L n) = (d * n ^ g : ℕ) := fun n => by
      rw [eulerChar_tensorPower X 𝒰 hL, eulerChar_eq_geomFibreH0Finrank X 𝒰 hL hv, hd]; push_cast; rfl
    have mul : ∀ (u v : O) {T : SmallScheme₄} {t : T ⟶ Sp k} (x : X.Pt t), ea (ι (u * v)) x = ea (ι u) (ea (ι v) x) :=
      fun u v _ _ x => by rw [map_mul]; exact Hom.comp_app _ _ _ x
    have one : ∀ {T : SmallScheme₄} {t : T ⟶ Sp k} (x : X.Pt t), ea (1 : End X) x = x :=
      fun x => Subtype.ext (Category.comp_id _)
    have k1 : ∀ {T : SmallScheme₄} {t : T ⟶ Sp k} (y x : X.Pt t),
        bil (cl _ hM) y x = bil (cl L hL) y (ea (ι (1 + star b * b)) x) := fun y x => by
      have : ea (ι (1 + star b * b)) x = x + ea (ι (star b)) (ea (ι b) x) := by
        rw [map_add, map_one, ← mul]; exact (Hom.add_app _ _ _ x).trans (by rw [← one x]; erw [one]; rfl)
      rw [this, bil_add_right, hr, star_star, cl_tensor hL (invertible_pullback _ hL), cl_pullback₂ _ hL, bil_add]
      congr 1; exact bil_picPullback_eq_bil_app _ _ _ _
    refine ⟨fun β N hN e => ?_, fun e => ?_⟩
    · have := chi_le X 𝒰 hM (invertible_tensorPower hL N) (by rw [c1]; exact_mod_cast p1.ne') (by rw [c2]; positivity)
        fun T t x hx y => by
          have h1 : N • x = ea (ι β) (ea (ι (1 + star b * b)) x) := by
            rw [← mul, e, map_natCast, ← nsmul_one]; exact (app_nsmul_id N t x).symm
          have h2 := hx T (𝟙 T) (Pt.res X (𝟙 T) rfl (ea (ι (star β)) y))
          rw [← picPullback_bil_eq_bil_res, picPullback_id] at h2
          rw [cl_tensorPower hL, bil_nsmul, ← bil_nsmul_right, h1, hr, ← k1, h2]
      rw [c1, c2] at this
      exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
    · have := chi_le X 𝒰 (invertible_tensorPower hL (hh X L (ι b) + 1)) hM (by rw [c2]; positivity)
        (by rw [c1]; exact_mod_cast p1.ne') fun T t x _ y => by
          rw [k1, e, map_zero]
          have : ea (0 : End X) x = 0 := map_zero (Pt.res X x.1 x.2)
          rw [this, bil_zero_right]
      rw [c1, c2] at this
      have h3 : d * (hh X L (ι b) + 1) ^ g ≤ hh X L (ι b) := by
        exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
      have h4 := Nat.le_self_pow hg.ne' (hh X L (ι b) + 1)
      nlinarith
  by_cases h : 1 + star b * b = 0
  · exact ⟨0, fun k _ _ X L hL ι hv hd hr => absurd h (key k X L hL ι hv hd hr).2⟩
  · obtain ⟨β, N, hN, e⟩ := ex_mul h
    exact ⟨_, fun k _ _ X L hL ι hv hd hr => (key k X L hL ι hv hd hr).1 β N hN e⟩
end UnitaryShimuraModels.Md
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace UnitaryShimuraModels.Md
open AbS Cl
variable {R : Type} [CommRing R] {g d : ℕ} {O : Type} [Ring O] [StarRing O]
def Cond (a : O) {X : AbS R g} (A : O → End X) (c : Pic X.A) : Prop :=
  IsRosatiFamily A c ∧ PullbackClassesLocallyEqual (-1) 1 c ∧ PullbackClassesLocallyEqual (A a) (A (star a)) c
section
variable {S : Type} [CommRing S] {X : AbS R g} {X' : AbS S g} {φ : R →+* S} {gA : X'.A ⟶ X.A} (bh : HomBaseChange)
  (hb : IsBC φ X X' gA) {c : Pic X.A} {c' : Pic X'.A} (hc : pbc gA c - c' ∈ Loc X'.f)
include hc
theorem nrmF_baseChange {α β : End X} (h : PullbackClassesLocallyEqual α β c) : PullbackClassesLocallyEqual (bcE bh hb α) (bcE bh hb β) c' := by
  have k : ∀ γ : End X, pbc gA (pbc (em γ) c) - pbc (em (bcE bh hb γ)) c' ∈ Loc X'.f := fun γ => by
    rw [picPullback_comp, ← endBaseChange_comp bh hb, ← picPullback_comp, ← map_sub]
    exact picPullback_mem_loc_of_mem_loc _ _ (𝟙 _) ((Hom.over _).trans (Category.comp_id _).symm) hc
  have := sub_mem (picPullback_mem_loc_of_mem_loc X'.f gA _ hb.pb.w h) (sub_mem (k α) (k β))
  rw [map_sub] at this
  rw [PullbackClassesLocallyEqual]; convert this using 1; abel
theorem cond_baseChange {a : O} {A : O → End X} (h : Cond a A c) : Cond a (fun b => bcE bh hb (A b)) c' := by
  refine ⟨fun b T t x y => ?_, by simpa using nrmF_baseChange bh hb hc h.2.1, nrmF_baseChange bh hb hc h.2.2⟩
  have k : ∀ x y : X'.Pt t, bil c' x y = bil c (push hb t x) (push hb t y) := fun x y => by
    rw [← bil_push, eq_comm, ← sub_eq_zero, ← bil_sub]; exact bil_of_mem_loc hc x y
  rw [k, k, push_end_app, push_end_app]; exact h.1 b _ _ _ _
end
def ActionTorsionFunctor (bh : HomBaseChange) {S : SmallScheme₄} (Y : Sys S g d) (a : O) (r m : ℕ) : Fn S where
  obj x := {p : (O →+* End (Y.X x)) × (Fin r → (TorsionPointFunctor Y m).obj x) // Cond a p.1 (cl _ (Y.inv x))}
  map ψ _ _ h p := ⟨((bcE bh (Y.bc ψ h)).comp p.1.1, fun j => (TorsionPointFunctor Y m).map ψ h (p.1.2 j)),
    cond_baseChange bh (Y.bc ψ h) (Y.localIso ψ h) p.2⟩
  map_id h p := Subtype.ext (Prod.ext (RingHom.ext fun b => (EndomorphismFunctor bh Y).map_id h (p.1.1 b))
    (funext fun j => (TorsionPointFunctor Y m).map_id h _))
  map_comp ψ ψ' _ _ _ h h' h'' p := Subtype.ext (Prod.ext
    (RingHom.ext fun b => (EndomorphismFunctor bh Y).map_comp ψ ψ' h h' h'' (p.1.1 b))
    (funext fun j => (TorsionPointFunctor Y m).map_comp ψ ψ' h h' h'' _))
theorem str_fin [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (bh : HomBaseChange) (io : IsogOf)
    [Algebra.FiniteType ℤ R] (hg : 0 < g) (Y : Sys (Sp R) g d) (a : O) (r : ℕ) {m : ℕ} (hm : 0 < m) :
    FinRep (ActionTorsionFunctor bh Y a r m) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let B := Module.finBasis ℤ O
  choose C hC using fun b : O => bound hg d b
  obtain ⟨hclo, P, hP, hfin, hbd⟩ := end_fin bh Y (Finset.univ.sup fun j => C (B j))
  refine ((hfin.pow (Module.finrank ℤ O)).prod ((torsionPointFunctor_finitelyRepresented io Y hm).pow r)).closed (G' := ActionTorsionFunctor bh Y a r m)
    (fun {T _ x} p => (fun j => ⟨p.1.1 (B j), hbd x _ fun k _ _ ψ => le_trans
      (hC (B j) k _ _ (Y.inv _) ((bcE bh (Y.bc ψ rfl)).comp p.1.1) (Y.va _) (Y.h0 _ k _)
        (cond_baseChange bh (Y.bc ψ rfl) (Y.localIso ψ rfl) p.2).1)
      (Finset.le_sup (f := fun j => C (B j)) (Finset.mem_univ j))⟩, p.1.2))
    (fun _ _ _ _ _ => rfl) (fun p p' e => ?_) fun {T _ x} q => ?_
  · have e2 := congrArg Prod.snd e
    refine Subtype.ext (Prod.ext ?_ e2)
    have : p.1.1.toAddMonoidHom.toIntLinearMap = p'.1.1.toAddMonoidHom.toIntLinearMap :=
      B.ext fun j => congrArg Subtype.val (congrFun (congrArg Prod.fst e) j)
    exact RingHom.ext fun b => LinearMap.congr_fun this b
  · let A : O →ₗ[ℤ] End (Y.X x) := B.constr ℤ fun j => (q.1 j).1
    have hc := fun (S : Type) [CommRing S] (φ : T →+* S) => Y.localIso φ (rfl : spm φ ≫ x = _)
    have hb := fun (S : Type) [CommRing S] (φ : T →+* S) => Y.bc φ (rfl : spm φ ≫ x = _)
    obtain ⟨J, hJ⟩ := ((hclo x (A 1) 1).and (IsClosedCondition.all fun b : O × O => hclo x (A (b.1 * b.2)) (A b.1 * A b.2))).and
      ((isClosedCondition_isRosatiFamily bh _ _ hb _ _ hc A).and ((isClosedCondition_pullbackClassesLocallyEqual bh _ _ hb _ _ hc (-1) 1).and
        (isClosedCondition_pullbackClassesLocallyEqual bh _ _ hb _ _ hc (A a) (A (star a)))))
    refine ⟨J, ?_⟩
    rintro T' _ ψ _ rfl
    rw [← hJ]
    simp only [map_one, map_mul, map_neg]
    constructor
    · rintro ⟨p, hp⟩
      have : (bcE bh (hb T' ψ)).toAddMonoidHom.toIntLinearMap ∘ₗ A = p.1.1.toAddMonoidHom.toIntLinearMap :=
        B.ext fun j => by
          rw [LinearMap.comp_apply, B.constr_basis]
          exact (congrArg Subtype.val (congrFun (congrArg Prod.fst hp) j)).symm
      have h : ∀ b, bcE bh (hb T' ψ) (A b) = p.1.1 b := fun b => LinearMap.congr_fun this b
      simp only [h, map_one, map_mul, true_and, implies_true]
      exact p.2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨(⟨⟨⟨fun b => bcE bh (hb T' ψ) (A b), h1⟩, fun b b' => h2 (b, b')⟩, by simp, by simp⟩,
        fun j => (TorsionPointFunctor Y m).map ψ rfl (q.2 j)), h3⟩, Prod.ext (funext fun j => Subtype.ext ?_) rfl⟩
      exact congrArg (bcE bh (hb T' ψ)) (B.constr_basis ℤ _ j)
end UnitaryShimuraModels.Md
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace UnitaryShimuraModels.Hf
open AbS Cl
theorem specMap_injective₇ {T T' : Type} [CommRing T] [CommRing T'] {a b : T →+* T'} (h : spm a = spm b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)
theorem HomScheme.hasDvrLifts_of_isClosed (bcE : AbelianSchemeBaseChangeExists) {S : Type} [CommRing S] {g g' : ℕ} {X : AbS S g} {Y : AbS S g'} (h : HomScheme X Y)
    (U : h.H.Opens) (hU : IsClosed (U : Set h.H)) : HasDvrLifts (U.ι ≫ h.π) := by
  intro Q hQ
  obtain ⟨σ, hσ⟩ := exists_ringHom_spm_eq (T := S) (T' := Q.R) Q.i₂
  obtain ⟨X₁, a₁, ha₁⟩ := bcE S Q.R σ g X
  obtain ⟨Y₁, b₁, hb₁⟩ := bcE S Q.R σ g' Y
  obtain ⟨X₂, a₂, ha₂⟩ := bcE Q.R Q.K (algebraMap _ _) g X₁
  obtain ⟨Y₂, b₂, hb₂⟩ := bcE Q.R Q.K (algebraMap _ _) g' Y₁
  have ha := AbelianSchemeRigidity.IsBC.comp' ha₁ ha₂
  have hb := AbelianSchemeRigidity.IsBC.comp' hb₁ hb₂
  obtain ⟨Φ₂, r₂⟩ := h.r2 ha hb (Q.i₁ ≫ U.ι) (by rw [specMap_comp_eq₁₃, hσ, Category.assoc]; exact Q.commSq.w)
  obtain ⟨Φ₁, e⟩ := AbelianSchemeRigidity.neron_homExtendsOverDvr_holds Q.R Q.K g g' X₁ Y₁ X₂ Y₂ a₂ b₂ ha₂ hb₂ Φ₂
  obtain ⟨l, r₁⟩ := h.r3 ha₁ hb₁ Φ₁
  have e1 : spm (algebraMap Q.R Q.K) ≫ l = Q.i₁ ≫ U.ι := (h.r4 ha hb (h.r5 ha₁ ha₂ e r₁) r₂).2 rfl
  have hl : Set.range l ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1 : l (spm (algebraMap Q.R Q.K) (IsLocalRing.closedPoint Q.K)) ∈ (U : Set h.H) := by
      rw [← Scheme.Hom.comp_apply, e1, Scheme.Hom.comp_apply]; exact (Q.i₁ _).2
    refine Specializes.mem_closed (Specializes.map ?_ l.continuous) hU h1
    refine (PrimeSpectrum.le_iff_specializes _ _).1 fun t ht => ?_
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective Q.R Q.K) t ((mem_asIdeal_spm_iff_map_eq_zero _ _ _).1 ht)]
    exact p.asIdeal.zero_mem
  refine ⟨⟨⟨IsOpenImmersion.lift U.ι l hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac]; exact e1
  · rw [IsOpenImmersion.lift_fac_assoc, h.ovr r₁, hσ]

theorem hom_desc (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) {g g' : ℕ} (Ob : ∀ (T : Type) [CommRing T], Type 1)
    (X : ∀ {T : Type} [CommRing T], Ob T → AbS T g) (Y : ∀ {T : Type} [CommRing T], Ob T → AbS T g')
    (B : ∀ {T T' : Type} [CommRing T] [CommRing T'] (_ : T →+* T') (o : Ob T) (o' : Ob T'),
      ((X o').A ⟶ (X o).A) → ((Y o').A ⟶ (Y o).A) → Prop)
    (B_bc : ∀ {T T' : Type} [CommRing T] [CommRing T'] {σ : T →+* T'} {o o' a b}, B σ o o' a b →
      IsBC σ (X o) (X o') a ∧ IsBC σ (Y o) (Y o') b)
    (B_ex : ∀ {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T') o, ∃ o' a b, B σ o o' a b)
    (B_refl : ∀ {T : Type} [CommRing T] (o : Ob T), B (RingHom.id T) o o (𝟙 _) (𝟙 _))
    (B_comp : ∀ {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {σ : T →+* T'} {τ : T' →+* T''}
      {o o' o'' a b a' b'}, B σ o o' a b → B τ o' o'' a' b' → B (τ.comp σ) o o'' (a' ≫ a) (b' ≫ b))
    (B_canc : ∀ {T T' : Type} [CommRing T] [CommRing T'] {σ : T →+* T'} {o o₁ o₂ a₁ b₁ a₂ b₂}, B σ o o₁ a₁ b₁ →
      B σ o o₂ a₂ b₂ → ∃ a b, B (RingHom.id T') o₂ o₁ a b ∧ a ≫ a₂ = a₁ ∧ b ≫ b₂ = b₁)
    (C : ∀ {T : Type} [CommRing T] (o : Ob T), Hom (X o) (Y o) → Prop)
    (down : ∀ {T T' : Type} [CommRing T] [CommRing T'] {σ : T →+* T'} {o o' a b} {Φ Φ'}, B σ o o' a b →
      Hom.m Φ' ≫ b = a ≫ Hom.m Φ → C o Φ → C o' Φ')
    (uniq : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] {o : Ob T} {Φ Φ'}, C o Φ → C o Φ' → Φ = Φ')
    (up : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (o : Ob T) (Φ) (ι : Type) [Finite ι] (Ω : ι → Type)
      [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c), (∀ t, (∀ c, φ c t = 0) → t = 0) →
      (∀ c, ∃ o' a b Φ', B (φ c) o o' a b ∧ Hom.m Φ' ≫ b = a ≫ Hom.m Φ ∧ C o' Φ') → C o Φ)
    {T : Type} [CommRing T] [IsNoetherianRing T] (o : Ob T) (h : HomScheme (X o) (Y o))
    (ι : Type) [Finite ι] (Ω : ι → Type) [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c)
    (hφ : ∀ t, (∀ c, φ c t = 0) → t = 0) (H : ∀ c, ∃ o' a b Φ, B (φ c) o o' a b ∧ C o' Φ) : ∃ Φ, C o Φ := by
  choose o' a b Φ hB hC using H
  choose z hz using fun c => h.r3 (B_bc (hB c)).1 (B_bc (hB c)).2 (Φ c)
  choose V hV1 hV2 hV3 using fun c => h.piece (Ω c) (z c)
  let U : h.H.Opens := ⨆ c, V c
  have hU : (U : Set h.H) = ⋃ c, V c := TopologicalSpace.Opens.coe_iSup _
  have := h.sep
  have := h.lft
  have := red_of_inj Ω φ hφ
  haveI : QuasiCompact (U.ι ≫ h.π) := by
    rw [HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)]
    refine isCompact_iff_compactSpace.1 (hU ▸ isCompact_iUnion fun c => ?_)
    exact isCompact_iff_compactSpace.2 ((HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).1 (hV2 c))
  haveI := universallyClosed_of_hasDvrLifts _ (h.hasDvrLifts_of_isClosed bcE U (hU ▸ isClosed_iUnion_of_finite hV1))
  haveI : IsProper (U.ι ≫ h.π) := {}
  have hr : ∀ c, Set.range (z c) ⊆ Set.range U.ι := fun c => by
    rw [Scheme.Opens.range_ι, hU]; exact (hV3 c).trans (Set.subset_iUnion (fun c => (V c : Set h.H)) c)
  let z' : ∀ c, Sp (Ω c) ⟶ U := fun c => IsOpenImmersion.lift U.ι (z c) (hr c)
  have hz' : ∀ c, z' c ≫ U.ι = z c := fun c => IsOpenImmersion.lift_fac _ _ _
  have hz'' : ∀ c, z' c ≫ U.ι ≫ h.π = spm (φ c) := fun c => by rw [reassoc_of% (hz' c), h.ovr (hz c)]
  have key : ∀ {T' : Type} [CommRing T'] {σ σ' : T →+* T'} {w o₁ o₂ a₁ b₁ a₂ b₂ Φ₁ Φ₂}, B σ o o₂ a₂ b₂ →
      h.Rep σ w a₂ b₂ Φ₂ → C o₂ Φ₂ → B σ' o o₁ a₁ b₁ → h.Rep σ' w a₁ b₁ Φ₁ → C o₁ Φ₁ := by
    intro T' _ σ σ' w o₁ o₂ a₁ b₁ a₂ b₂ Φ₁ Φ₂ B₂ r₂ C₂ B₁ r₁
    obtain rfl : σ = σ' := specMap_injective₇ ((h.ovr r₂).symm.trans (h.ovr r₁))
    obtain ⟨a, b, B', rfl, rfl⟩ := B_canc B₁ B₂
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ (B_bc B').1 (B_bc B').2
    have r := h.r5 (B_bc B₂).1 (B_bc B').1 (hβ Φ₂).1 r₂
    rw [show spm (RingHom.id T') ≫ w = w by simp [spm]] at r
    rw [(h.r4 (B_bc B₁).1 (B_bc B₁).2 r₁ r).1 rfl]
    exact down B' (hβ Φ₂).1 C₂
  let R : ∀ (T' : Type) [CommRing T'], (Sp T' ⟶ U) → Prop := fun T' _ w =>
    ∃ σ o₁ a₁ b₁ Φ₁, B σ o o₁ a₁ b₁ ∧ h.Rep σ (w ≫ U.ι) a₁ b₁ Φ₁ ∧ C o₁ Φ₁
  have loc : ∀ (T' : Type) [CommRing T'] [IsNoetherianRing T'] (w : Sp T' ⟶ U) (J : Set ι)
      (ψ : ∀ c : J, T' →+* Ω c), (∀ c, spm (ψ c) ≫ w = z' c) → (∀ t, (∀ c, ψ c t = 0) → t = 0) → R T' w := by
    intro T' _ _ w J ψ h1 h2
    obtain ⟨σ, hσ⟩ := exists_ringHom_spm_eq (w ≫ U.ι ≫ h.π)
    obtain ⟨o₁, a₁, b₁, B₁⟩ := B_ex σ o
    obtain ⟨Φ₁, r₁⟩ := h.r2 (B_bc B₁).1 (B_bc B₁).2 (w ≫ U.ι) (by rw [hσ, Category.assoc])
    refine ⟨σ, o₁, a₁, b₁, Φ₁, B₁, r₁, ?_⟩
    refine up o₁ Φ₁ J (fun c => Ω c) ψ h2 fun c => ?_
    obtain ⟨o₂, a₂, b₂, B₂⟩ := B_ex (ψ c) o₁
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ (B_bc B₂).1 (B_bc B₂).2
    refine ⟨o₂, a₂, b₂, β Φ₁, B₂, (hβ Φ₁).1, key (hB c) (hz c) (hC c) (B_comp B₁ B₂) ?_⟩
    rw [← hz', ← h1, Category.assoc]
    exact h.r5 (B_bc B₁).1 (B_bc B₂).1 (hβ Φ₁).1 r₁
  have bc : ∀ (T T' : Type) [CommRing T] [CommRing T'] [IsNoetherianRing T] [IsNoetherianRing T'] (φ : T →+* T') z,
      R T z → R T' (spm φ ≫ z) := by
    rintro T₁ T₂ _ _ _ _ τ w ⟨σ, o₁, a₁, b₁, Φ₁, B₁, r₁, C₁⟩
    obtain ⟨o₂, a₂, b₂, B₂⟩ := B_ex τ o₁
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ (B_bc B₂).1 (B_bc B₂).2
    refine ⟨_, o₂, _, _, β Φ₁, B_comp B₁ B₂, ?_, down B₂ (hβ Φ₁).1 C₁⟩
    rw [Category.assoc]
    exact h.r5 (B_bc B₁).1 (B_bc B₂).1 (hβ Φ₁).1 r₁
  have fn : ∀ (T₁ : Type) [CommRing T₁] [IsNoetherianRing T₁] z z', R T₁ z → R T₁ z' →
      z ≫ U.ι ≫ h.π = z' ≫ U.ι ≫ h.π → z = z' := by
    rintro T₁ _ _ w w' ⟨σ, o₁, a₁, b₁, Φ₁, B₁, r₁, C₁⟩ ⟨σ', o₂, a₂, b₂, Φ₂, B₂, r₂, C₂⟩ e
    obtain ⟨Φ₃, r₃⟩ := h.r2 (B_bc B₁).1 (B_bc B₁).2 (w' ≫ U.ι)
      (by rw [Category.assoc, ← e, ← Category.assoc, h.ovr r₁])
    rw [← cancel_mono U.ι]
    exact (h.r4 (B_bc B₁).1 (B_bc B₁).2 r₁ r₃).2 (uniq C₁ (key B₂ r₂ C₂ B₁ r₃))
  obtain ⟨s, hs, hs', -⟩ := sect (U.ι ≫ h.π) R bc fn Ω z' (by simp only [hz'']; exact dense_of_inj Ω φ hφ) loc
  · obtain ⟨σ, o₁, a₁, b₁, Φ₁, B₁, r₁, C₁⟩ := loc T s Set.univ (fun c => φ c)
      (fun c => by rw [← hz'', Category.assoc]; exact hs' c) (fun t ht => hφ t fun c => ht ⟨c, trivial⟩)
    obtain ⟨Φ₀, r₀⟩ := h.r2 (B_bc (B_refl o)).1 (B_bc (B_refl o)).2 (s ≫ U.ι)
      (by rw [Category.assoc, hs]; simp [spm])
    exact ⟨Φ₀, key B₁ r₁ C₁ (B_refl o) r₀⟩
end UnitaryShimuraModels.Hf
end
end
