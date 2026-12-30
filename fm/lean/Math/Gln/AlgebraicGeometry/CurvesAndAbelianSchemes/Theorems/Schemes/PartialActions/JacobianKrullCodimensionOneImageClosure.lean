import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.IntegrallyClosedSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.PartialAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentGeometricallyConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.Reduced
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.DomainValuationRingStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.ResidueFieldTranscendenceDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Dimension.KrullStalkClosureDimensionFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.AffineOpenIntegral
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Dimension.KrullDimensionTranscendenceDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Birational.KrullProperModelOfValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Dimension.KrullFlatPullbackStalkDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOverAlgClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentFiniteIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Normalization.FiniteNormalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Birational.KrullStalkIsoCodimensionOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianCompatibleActionStalkIsomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianClosureOfImage
section
namespace FermatProofs.S_AlgebraicGeometry_isIntegrallyClosed_sections_of_smooth_of_forall_isIntegrallyClosed_sections

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsIntegral X] [IsIntegral Y]
    (hY : ∀ V : Y.Opens, IsAffineOpen V → IsIntegrallyClosed Γ(Y, V))
    (U : X.Opens) (hU : IsAffineOpen U) : IsIntegrallyClosed Γ(X, U) := by
  refine AlgebraicGeometry.IsIntegral.isIntegrallyClosed_sections_of_forall_isIntegrallyClosed_stalk
    (X := X) (fun x => ?_) U hU

  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  replace hV : IsAffineOpen (V : Y.Opens) := hV

  haveI : IsAffine (V : Scheme.{u}) := hV
  have hne : Nonempty (V : Scheme.{u}) := ⟨⟨f.base x, hxV⟩⟩
  haveI : IsIntegral (V : Scheme.{u}) := isIntegral_of_isOpenImmersion (Scheme.Opens.ι V)
  haveI : IsDomain Γ((V : Scheme.{u}), ⊤) := inferInstance
  haveI : IsIntegrallyClosed Γ((V : Scheme.{u}), ⊤) := by
    haveI : IsIntegrallyClosed Γ(Y, V) := hY V hV
    exact IsIntegrallyClosed.of_equiv (Scheme.Opens.topIso V).commRingCatIsoToRingEquiv.symm

  haveI : Smooth (f ∣_ V) := inferInstance
  have hx' : x ∈ f ⁻¹ᵁ V := hxV
  have h2 := (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk (f ∣_ V) ⟨x, hx'⟩).2
  have e2 : ((f ⁻¹ᵁ V : X.Opens) : Scheme.{u}).presheaf.stalk ⟨x, hx'⟩ ≅ X.presheaf.stalk x :=
    (f ⁻¹ᵁ V).stalkIso ⟨x, hx'⟩
  haveI := h2
  exact IsIntegrallyClosed.of_equiv e2.commRingCatIsoToRingEquiv

end S_AlgebraicGeometry_isIntegrallyClosed_sections_of_smooth_of_forall_isIntegrallyClosed_sections
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIntegrallyClosed_sections_of_smooth_of_forall_isIntegrallyClosed_sections
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsIntegral X] [IsIntegral Y]
    (hY : ∀ V : Y.Opens, IsAffineOpen V → IsIntegrallyClosed Γ(Y, V))
    (U : X.Opens) (hU : IsAffineOpen U) : IsIntegrallyClosed Γ(X, U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIntegrallyClosed_sections_of_smooth_of_forall_isIntegrallyClosed_sections.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra (SchemeHomOver)

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw PartialAction RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent"
p2m_open "GoodReductionJacobian"

namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "pair Defined liftDom liftDom_ι act_coe modelPoint modelPoint_coe Compatible Maximal hom_comp mk dom dense_dom hom"
p2m_open "GoodReductionJacobian.PartialAction"

namespace InducedOperation

section Points

variable {B T'' T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {t'' : T'' ⟶ B} {g : A ⟶ B}

theorem comp_comp (ψ' : T'' ⟶ T') (hψ' : ψ' ≫ t' = t'') (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t g) :
    schemeHomOverComp ψ' hψ' (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp (ψ' ≫ ψ) (by rw [Category.assoc, hψ, hψ']) x :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem comp_congr {ψ₁ ψ₂ : T' ⟶ T} (e : ψ₁ = ψ₂) (h₁ : ψ₁ ≫ t = t') (h₂ : ψ₂ ≫ t = t')
    (x : SchemeHomOver t g) :
    schemeHomOverComp ψ₁ h₁ x = schemeHomOverComp ψ₂ h₂ x := by
  subst e; rfl

end Points

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

theorem pair_comp {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) :
    pair (schemeHomOverComp ψ hψ γ) (schemeHomOverComp ψ hψ x) = ψ ≫ pair γ x := by
  apply pullback.hom_ext <;>
    simp only [pair, schemeHomOverComp_coe, pullback.lift_fst, pullback.lift_snd, Category.assoc]

theorem comp_mul (L : RelativeGroupLaw k f) {T' T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {t' : T' ⟶ Spec (CommRingCat.of k)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x y : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.mul t x y) =
      L.mul t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) :=
  L.mul_natural t t' ψ hψ x y

theorem liftDom_eq (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x)
    (φ : T ⟶ (a.dom : Scheme.{u})) (h : φ ≫ a.dom.ι = pair γ x) : a.liftDom γ x hd = φ := by
  rw [← cancel_mono a.dom.ι, liftDom_ι, h]

section Chart

variable (L : RelativeGroupLaw k f) {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
  (hι : ι ≫ p = V.ι ≫ f)

abbrev q (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k)) :
    pullback f p ⟶ Spec (CommRingCat.of k) :=
  pullback.fst f p ≫ f

def U₁ (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k))
    (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι] : (pullback f p).Opens :=
  pullback.snd f p ⁻¹ᵁ (Scheme.Hom.opensRange ι)

abbrev tU (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k))
    (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι] :
    ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of k) :=
  (U₁ f p ι).ι ≫ q f p

def γU (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k))
    (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι] : SchemeHomOver (tU f p ι) f :=
  ⟨(U₁ f p ι).ι ≫ pullback.fst f p, rfl⟩

@[scoped simp] theorem γU_coe (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k))
    (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι] :
    (γU f p ι).1 = (U₁ f p ι).ι ≫ pullback.fst f p := rfl

def vLift (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k))
    (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι] :
    ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
  IsOpenImmersion.lift ι ((U₁ f p ι).ι ≫ pullback.snd f p) (by
    rintro _ ⟨z, rfl⟩
    exact z.2)

@[reassoc (attr := simp)]
theorem vLift_ι (f : G ⟶ Spec (CommRingCat.of k)) (p : P ⟶ Spec (CommRingCat.of k))
    (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι] :
    vLift f p ι ≫ ι = (U₁ f p ι).ι ≫ pullback.snd f p :=
  IsOpenImmersion.lift_fac _ _ _

include hι in
theorem vLift_comp : (vLift f p ι ≫ V.ι) ≫ f = tU f p ι := by
  rw [Category.assoc, ← hι, vLift_ι_assoc, ← pullback.condition]

def vU : SchemeHomOver (tU f p ι) f := ⟨vLift f p ι ≫ V.ι, vLift_comp ι hι⟩

@[scoped simp] theorem liftedPoint_val_eq_vLift_comp : (vU ι hι).1 = vLift f p ι ≫ V.ι := rfl

def mU : SchemeHomOver (tU f p ι) f := L.mul (tU f p ι) (γU f p ι) (vU ι hι)

def W : ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}).Opens := (mU L ι hι).1 ⁻¹ᵁ V

def dom₀ : (pullback f p).Opens := (U₁ f p ι).ι ''ᵁ (W L ι hι)

def isoW : ((W L ι hι : ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}).Opens) : Scheme.{u}) ≅
    ((dom₀ L ι hι : (pullback f p).Opens) : Scheme.{u}) :=
  (U₁ f p ι).ι.isoImage (W L ι hι)

@[reassoc]
theorem domainIso_hom_comp_inclusion : (isoW L ι hι).hom ≫ (dom₀ L ι hι).ι = (W L ι hι).ι ≫ (U₁ f p ι).ι :=
  Scheme.Hom.isoImage_hom_ι _ _

@[reassoc]
theorem domainIso_inv_comp_inclusion : (isoW L ι hι).inv ≫ (W L ι hι).ι ≫ (U₁ f p ι).ι = (dom₀ L ι hι).ι :=
  Scheme.Hom.isoImage_inv_ι _ _

def mW : ((W L ι hι : ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}).Opens) : Scheme.{u}) ⟶
    (V : Scheme.{u}) :=
  (mU L ι hι).1 ∣_ V

@[reassoc]
theorem restrictedMul_comp_inclusion : mW L ι hι ≫ V.ι = (W L ι hι).ι ≫ (mU L ι hι).1 := morphismRestrict_ι _ _

def hom₀ : ((dom₀ L ι hι : (pullback f p).Opens) : Scheme.{u}) ⟶ P :=
  (isoW L ι hι).inv ≫ mW L ι hι ≫ ι

include hι in

theorem hom₀_comp : hom₀ L ι hι ≫ p = (dom₀ L ι hι).ι ≫ pullback.snd f p ≫ p := by
  simp only [hom₀, Category.assoc]
  rw [hι, restrictedMul_comp_inclusion_assoc, (mU L ι hι).2, domainIso_inv_comp_inclusion_assoc]
  dsimp only [q]
  rw [pullback.condition]

section TPoints

variable {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
  (v w : SchemeHomOver t (V.ι ≫ f))

def liftU : T ⟶ ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}) :=
  IsOpenImmersion.lift (U₁ f p ι).ι (pair γ (modelPoint ι hι v)) (by
    rintro _ ⟨τ, rfl⟩
    rw [Scheme.Opens.range_ι]
    show pullback.snd f p (pair γ (modelPoint ι hι v) τ) ∈ Scheme.Hom.opensRange ι
    rw [← Scheme.Hom.comp_apply, pair, pullback.lift_snd, modelPoint_coe, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩)

@[reassoc (attr := simp)]
theorem liftU_ι : liftU ι hι γ v ≫ (U₁ f p ι).ι = pair γ (modelPoint ι hι v) :=
  IsOpenImmersion.lift_fac _ _ _

theorem openLift_comp_structureMap : liftU ι hι γ v ≫ tU f p ι = t := by
  rw [tU, q, liftU_ι_assoc, pair, pullback.lift_fst_assoc]
  exact γ.2

theorem comp_openLift_universalGroupPoint : schemeHomOverComp (liftU ι hι γ v) (openLift_comp_structureMap ι hι γ v) (γU f p ι) = γ :=
  Subtype.ext (by
    simp only [schemeHomOverComp_coe, γU_coe, liftU_ι_assoc, pair, pullback.lift_fst])

theorem openLift_comp_vLift : liftU ι hι γ v ≫ vLift f p ι = v.1 := by
  rw [← cancel_mono ι, Category.assoc, vLift_ι, liftU_ι_assoc, pair, pullback.lift_snd,
    modelPoint_coe]

theorem comp_openLift_universalOpenPoint : schemeHomOverComp (liftU ι hι γ v) (openLift_comp_structureMap ι hι γ v) (vU ι hι) =
    NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) :=
  Subtype.ext (by
    simp only [schemeHomOverComp_coe, liftedPoint_val_eq_vLift_comp, NeronModelInfra.schemeHomOverComp_coe,
      ← Category.assoc, openLift_comp_vLift])

theorem comp_openLift_universalProduct : schemeHomOverComp (liftU ι hι γ v) (openLift_comp_structureMap ι hι γ v) (mU L ι hι) =
    L.mul t γ (NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) := by
  rw [mU, comp_mul, comp_openLift_universalGroupPoint, comp_openLift_universalOpenPoint]

variable (hvw : NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
  L.mul t γ (NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)))

include hvw in
theorem openLift_comp_universalProduct_coe : liftU ι hι γ v ≫ (mU L ι hι).1 = w.1 ≫ V.ι := by
  have h := congrArg Subtype.val ((comp_openLift_universalProduct L ι hι γ v).trans hvw.symm)
  simpa only [schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe] using h

include hvw in
theorem range_openLift_subset :
    Set.range (liftU ι hι γ v) ⊆ ((W L ι hι : ((U₁ f p ι : (pullback f p).Opens) :
      Scheme.{u}).Opens) : Set _) := by
  rintro _ ⟨τ, rfl⟩
  show (mU L ι hι).1 (liftU ι hι γ v τ) ∈ V
  rw [← Scheme.Hom.comp_apply, openLift_comp_universalProduct_coe L ι hι γ v w hvw, Scheme.Hom.comp_apply]
  exact (w.1 τ).2

def liftW : T ⟶ ((W L ι hι : ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}).Opens) :
    Scheme.{u}) :=
  IsOpenImmersion.lift (W L ι hι).ι (liftU ι hι γ v) (by
    rw [Scheme.Opens.range_ι]; exact range_openLift_subset L ι hι γ v w hvw)

@[reassoc (attr := simp)]
theorem liftW_ι : liftW L ι hι γ v w hvw ≫ (W L ι hι).ι = liftU ι hι γ v :=
  IsOpenImmersion.lift_fac _ _ _

theorem pair_modelPoint_eq_domainLift_comp :
    pair γ (modelPoint ι hι v) = (liftW L ι hι γ v w hvw ≫ (isoW L ι hι).hom) ≫ (dom₀ L ι hι).ι := by
  rw [Category.assoc, domainIso_hom_comp_inclusion, liftW_ι_assoc, liftU_ι]

include hvw in
theorem range_pair_subset_dom₀ :
    Set.range (pair γ (modelPoint ι hι v)) ⊆ ((dom₀ L ι hι : (pullback f p).Opens) : Set _) := by
  rw [pair_modelPoint_eq_domainLift_comp L ι hι γ v w hvw]
  rintro _ ⟨τ, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact (_ : ↥(dom₀ L ι hι)).2

theorem domainLift_comp_restrictedProduct : liftW L ι hι γ v w hvw ≫ mW L ι hι = w.1 := by
  rw [← cancel_mono V.ι, Category.assoc, restrictedMul_comp_inclusion, liftW_ι_assoc, openLift_comp_universalProduct_coe L ι hι γ v w hvw]

theorem domainLift_comp_domainIso_comp_actionHom : (liftW L ι hι γ v w hvw ≫ (isoW L ι hι).hom) ≫ hom₀ L ι hι = w.1 ≫ ι := by
  rw [hom₀, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, domainLift_comp_restrictedProduct]

end TPoints

def idV (V : G.Opens) : SchemeHomOver (V.ι ≫ f) (V.ι ≫ f) := ⟨𝟙 _, Category.id_comp _⟩

theorem openIdentityPoint_eq_one_mul : NeronModelInfra.schemeHomOverComp (idV V) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
    L.mul (V.ι ≫ f) (L.one _)
      (NeronModelInfra.schemeHomOverComp (idV V) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) := by
  rw [L.one_mul]

theorem nonempty_W [Nonempty (V : Scheme.{u})] :
    Nonempty ((W L ι hι : ((U₁ f p ι : (pullback f p).Opens) : Scheme.{u}).Opens) :
      Scheme.{u}) :=
  Nonempty.map (liftW L ι hι (L.one _) (idV V) (idV V) (openIdentityPoint_eq_one_mul L)) inferInstance

theorem dense_dom₀ [Nonempty (V : Scheme.{u})] [IrreducibleSpace ↥(pullback f p)] :
    Dense ((dom₀ L ι hι : (pullback f p).Opens) : Set ↥(pullback f p)) := by
  refine (dom₀ L ι hι).2.dense ?_
  obtain ⟨x⟩ := nonempty_W L ι hι
  exact ⟨_, ((isoW L ι hι).hom x).2⟩

end Chart

section Extension

variable (L : RelativeGroupLaw k f) {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
  (hι : ι ≫ p = V.ι ≫ f) [Nonempty (V : Scheme.{u})] [IrreducibleSpace ↥(pullback f p)]

def chart : (pullback f p).PartialMap P := ⟨dom₀ L ι hι, dense_dom₀ L ι hι, hom₀ L ι hι⟩

@[scoped simp] theorem chart_domain : (chart L ι hι).domain = dom₀ L ι hι := rfl
@[scoped simp] theorem chart_hom : (chart L ι hι).hom = hom₀ L ι hι := rfl

def ρ : (pullback f p) ⤏ P := (chart L ι hι).toRationalMap

variable [IsReduced (pullback f p)] [P.IsSeparated]

theorem toPartialMap_domain : (ρ L ι hι).toPartialMap.domain = (ρ L ι hι).domain := rfl

include hι in

theorem toPartialMap_hom_comp :
    (ρ L ι hι).toPartialMap.hom ≫ p =
      (ρ L ι hι).toPartialMap.domain.ι ≫ pullback.snd f p ≫ p := by
  letI : (pullback f p).Over (Spec (CommRingCat.of k)) := ⟨q f p⟩
  letI : P.Over (Spec (CommRingCat.of k)) := ⟨p⟩
  haveI : (chart L ι hι).IsOver (Spec (CommRingCat.of k)) := by
    rw [Scheme.PartialMap.isOver_iff]
    show hom₀ L ι hι ≫ p = (dom₀ L ι hι).ι ≫ pullback.fst f p ≫ f
    rw [hom₀_comp, pullback.condition]
  haveI : (ρ L ι hι).IsOver (Spec (CommRingCat.of k)) := by
    unfold ρ; infer_instance
  have h : (ρ L ι hι).toPartialMap.IsOver (Spec (CommRingCat.of k)) := inferInstance
  rw [Scheme.PartialMap.isOver_iff] at h
  have h' : (ρ L ι hι).toPartialMap.hom ≫ p =
      (ρ L ι hι).toPartialMap.domain.ι ≫ pullback.fst f p ≫ f := h
  rw [h', pullback.condition]

def action : PartialAction k f p where
  dom := (ρ L ι hι).toPartialMap.domain
  dense_dom := (ρ L ι hι).toPartialMap.dense_domain
  hom := (ρ L ι hι).toPartialMap.hom
  hom_comp := toPartialMap_hom_comp L ι hι

theorem action_dom : (action L ι hι).dom = (ρ L ι hι).domain := rfl

theorem dom₀_le : dom₀ L ι hι ≤ (action L ι hι).dom :=
  (chart L ι hι).le_domain_toRationalMap

theorem homOfLE_hom :
    (pullback f p).homOfLE (dom₀_le L ι hι) ≫ (action L ι hι).hom = hom₀ L ι hι := by
  have := (chart L ι hι).toPartialMap_toRationalMap_restrict
  rwa [Scheme.PartialMap.restrict_hom] at this

include hι in

theorem compatible : (action L ι hι).Compatible L V ι hι := by
  intro T t γ v w hvw
  have hd : (action L ι hι).Defined γ (modelPoint ι hι v) :=
    (range_pair_subset_dom₀ L ι hι γ v w hvw).trans (dom₀_le L ι hι)
  refine ⟨hd, Subtype.ext ?_⟩
  have hlift : (action L ι hι).liftDom γ (modelPoint ι hι v) hd =
      (liftW L ι hι γ v w hvw ≫ (isoW L ι hι).hom) ≫
        (pullback f p).homOfLE (dom₀_le L ι hι) :=
    liftDom_eq _ _ _ hd _ (by
      rw [Category.assoc, Scheme.homOfLE_ι, ← pair_modelPoint_eq_domainLift_comp])
  rw [act_coe, hlift, Category.assoc, homOfLE_hom, domainLift_comp_domainIso_comp_actionHom, modelPoint_coe]

theorem maximal : (action L ι hι).Maximal := by
  intro U' h' hle heq
  refine le_antisymm ?_ hle
  let π' : (pullback f p).PartialMap P :=
    ⟨U', (action L ι hι).dense_dom.mono (by exact_mod_cast hle), h'⟩
  have hres : π'.restrict (action L ι hι).dom (action L ι hι).dense_dom hle =
      (ρ L ι hι).toPartialMap := by
    have hh : (pullback f p).homOfLE hle ≫ π'.hom = (ρ L ι hι).toPartialMap.hom := heq
    unfold Scheme.PartialMap.restrict
    rw [hh]
    rfl
  have hρ : π'.toRationalMap = ρ L ι hι := by
    rw [← Scheme.PartialMap.restrict_toRationalMap π' (action L ι hι).dom (action L ι hι).dense_dom
      hle, hres, Scheme.RationalMap.toRationalMap_toPartialMap]
  calc U' = π'.domain := rfl
    _ ≤ π'.toRationalMap.domain := π'.le_domain_toRationalMap
    _ = (action L ι hι).dom := by rw [hρ]; rfl

end Extension

section Structure

variable (L : RelativeGroupLaw k f)

include L in
theorem geometricallyIrreducible [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G] :
    GeometricallyIrreducible f := by
  obtain ⟨G₀, i, L₀, hoi, -, -, hgi, -, hrange, -⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k L
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  haveI : IsIso i :=
    (isIso_iff_isOpenImmersion_and_epi_base i).mpr ⟨hoi, (TopCat.epi_iff_surjective _).mpr hsurj⟩
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible i f).mp hgi

theorem isReduced_pullback [Smooth f] [IsReduced P] [IsLocallyNoetherian P] :
    IsReduced (pullback f p) :=
  AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.snd f p)

theorem valuativeCriterion_existence [IsProper p] : ValuativeCriterion.Existence p := by
  have h : UniversallyClosed p := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  exact h.1

theorem valuationRing_of_ringKrullDim_le_one (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] [IsIntegrallyClosed R] (h : ringKrullDim R ≤ 1) :
    ValuationRing R := by
  haveI : Ring.KrullDimLE 1 R := Order.KrullDimLE.mk (by rw [Nat.cast_one]; exact h)
  have key : IsIntegrallyClosed R ∧
      ∀ Q : Ideal R, Q ≠ ⊥ → Q.IsPrime → Q = IsLocalRing.maximalIdeal R :=
    ⟨inferInstance, fun Q hQ hQ' => IsLocalRing.eq_maximalIdeal (hQ'.isMaximal_of_ne_bot hQ)⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 2 4).mpr key

theorem isIntegrallyClosed_stalk [Smooth f] [IsIntegral P] [IsIntegral (pullback f p)]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y)) (z : ↥(pullback f p)) :
    IsIntegrallyClosed ((pullback f p).presheaf.stalk z) := by
  have hP : ∀ U : P.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(P, U) := fun U hU =>
    AlgebraicGeometry.IsIntegral.isIntegrallyClosed_sections_of_forall_isIntegrallyClosed_stalk hn U hU
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ z)
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  haveI : IsDomain Γ(pullback f p, U) := IsIntegral.component_integral U
  haveI : IsIntegrallyClosed Γ(pullback f p, U) :=
    AlgebraicGeometry.isIntegrallyClosed_sections_of_smooth_of_forall_isIntegrallyClosed_sections
      (pullback.snd f p) hP U hU
  let _ := (pullback f p).presheaf.algebra_section_stalk (⟨z, hzU⟩ : U)
  have := hU.isLocalization_stalk ⟨z, hzU⟩
  exact isIntegrallyClosed_of_isLocalization ((pullback f p).presheaf.stalk z)
    (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)

theorem valuationRing_stalk [Smooth f] [IsIntegral P] [LocallyOfFiniteType p]
    [IsIntegral (pullback f p)]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y)) (z : ↥(pullback f p))
    (hz : ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1) :
    ValuationRing ((pullback f p).presheaf.stalk z) := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsLocallyNoetherian (pullback f p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f p)
  haveI := isIntegrallyClosed_stalk hn z
  exact valuationRing_of_ringKrullDim_le_one _ hz

end Structure

section Assembly

theorem exists_partialAction (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f) :
    ∃ a : PartialAction k f p, a.Compatible L V ι hι ∧ a.Maximal ∧
      ∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom := by
  haveI : GeometricallyIrreducible f := geometricallyIrreducible L
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsReduced (pullback f p) := isReduced_pullback
  haveI : IrreducibleSpace ↥(pullback f p) := inferInstance
  haveI : IsIntegral (pullback f p) := isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : P.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  refine ⟨action L ι hι, compatible L ι hι, maximal L ι hι, fun z hz => ?_⟩
  rw [action_dom]
  exact Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk
    (pullback.snd f p ≫ p) p (valuativeCriterion_existence (p := p)) (chart L ι hι)
    (hom₀_comp L ι hι) z (valuationRing_stalk hn z hz)

end Assembly

end InducedOperation
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian.PartialAction.InducedOperation"

end PartialAction
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian.PartialAction.InducedOperation FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian.PartialAction"

end GoodReductionJacobian
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian.PartialAction.InducedOperation FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian.PartialAction.InducedOperation FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra _root_.GoodReductionJacobian _root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.GoodReductionJacobian in

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f) :
    ∃ a : PartialAction k f p, a.Compatible L V ι hι ∧ a.Maximal ∧
      ∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom :=
  GoodReductionJacobian.PartialAction.InducedOperation.exists_partialAction k f L p hn V ι hι
end S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_partialAction_compatible_maximal_of_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f) :
    ∃ a : PartialAction k f p, a.Compatible L V ι hι ∧ a.Maximal ∧
      ∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_partialAction_compatible_maximal_of_isProper.solution
end
section
namespace FermatProofs.S_ValuationSubring_trdeg_residueField_le_trdeg

set_option autoImplicit false

open Cardinal

namespace ValuationSubring
p2m_export "ValuationSubring" "comap mem_comap toSubring ext valuation_le_one_iff algebra valuation inclusion"
namespace ResidueTrdeg
p2m_open "ValuationSubring"

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)

abbrev B : ValuationSubring K := A.comap (algebraMap K L)

def resHom : B K A →+* A :=
  (algebraMap K L).restrict (B K A).toSubring A.toSubring (fun _ hx => hx)

@[scoped simp] lemma coe_resHom_apply (b : B K A) : ((resHom K A b : A) : L) = algebraMap K L (b : K) := rfl

lemma algebraMap_comp_resHom :
    (algebraMap A L).comp (resHom K A) = (algebraMap K L).comp (algebraMap (B K A) K) := by
  ext b
  rfl

theorem algebraicIndependent_lift
    [Algebra (IsLocalRing.ResidueField (B K A)) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : B K A,
      algebraMap (IsLocalRing.ResidueField (B K A)) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩)
    {ι : Type*} (y : ι → A)
    (hind : AlgebraicIndependent (IsLocalRing.ResidueField (B K A))
      (fun i => IsLocalRing.residue A (y i))) :
    AlgebraicIndependent K (fun i => ((y i : A) : L)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0

  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hP0
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image P.support
    (fun m => A.valuation (algebraMap K L (P.coeff m))) hsupp
  set c : K := P.coeff m₀ with hc
  have hc0 : c ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm₀

  set Q : MvPolynomial ι K := MvPolynomial.C c⁻¹ * P with hQ
  have hQcoeff : ∀ m, Q.coeff m = c⁻¹ * P.coeff m := fun m => by
    rw [hQ, CompatibilityTheory.MvPolynomial.coeff_C_mul]
  have hQm₀ : Q.coeff m₀ = 1 := by rw [hQcoeff, ← hc, inv_mul_cancel₀ hc0]
  have hQeval : MvPolynomial.aeval (fun i => ((y i : A) : L)) Q = 0 := by
    rw [hQ, map_mul, hP, mul_zero]

  have hQmem : ∀ m, algebraMap K L (Q.coeff m) ∈ A := by
    intro m
    rw [← A.valuation_le_one_iff, hQcoeff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hm : m ∈ P.support
    · have hle := hmax m hm
      have hcv : A.valuation (algebraMap K L c) ≠ 0 := by
        rw [Ne, Valuation.zero_iff, map_eq_zero]
        exact hc0
      calc (A.valuation (algebraMap K L c))⁻¹ * A.valuation (algebraMap K L (P.coeff m))
          ≤ (A.valuation (algebraMap K L c))⁻¹ * A.valuation (algebraMap K L c) := by
            gcongr
        _ = 1 := inv_mul_cancel₀ hcv
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hm, map_zero, map_zero, mul_zero]
      exact zero_le_one

  obtain ⟨QB, hQB⟩ : Q ∈ Set.range (MvPolynomial.map (algebraMap (B K A) K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro d hd
    obtain ⟨m, -, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.mp hd
    exact ⟨⟨Q.coeff m, hQmem m⟩, rfl⟩

  have heval : MvPolynomial.eval₂ (resHom K A) y QB = 0 := by
    have h : algebraMap A L (MvPolynomial.eval₂ (resHom K A) y QB) = 0 := by
      rw [MvPolynomial.eval₂_comp_left, algebraMap_comp_resHom, ← MvPolynomial.eval₂_map, hQB]
      exact hQeval
    apply Subtype.val_injective
    show algebraMap A L (MvPolynomial.eval₂ (resHom K A) y QB) = algebraMap A L 0
    rw [h, map_zero]

  have hres : MvPolynomial.aeval (fun i => IsLocalRing.residue A (y i))
      (MvPolynomial.map (IsLocalRing.residue (B K A)) QB) = 0 := by
    have h1 := congrArg (IsLocalRing.residue A) heval
    rw [map_zero, MvPolynomial.eval₂_comp_left] at h1
    have h2 : (IsLocalRing.residue A).comp (resHom K A) =
        (algebraMap (IsLocalRing.ResidueField (B K A)) (IsLocalRing.ResidueField A)).comp
          (IsLocalRing.residue (B K A)) := by
      ext b
      simp only [RingHom.comp_apply]
      rw [hcompat b]
      rfl
    rw [h2, ← MvPolynomial.eval₂_map] at h1
    rw [MvPolynomial.aeval_def]
    exact h1
  have hzero : MvPolynomial.map (IsLocalRing.residue (B K A)) QB = 0 :=
    (algebraicIndependent_iff.mp hind) _ hres

  have h1 : QB.coeff m₀ = 1 := by
    have h : algebraMap (B K A) K (QB.coeff m₀) = algebraMap (B K A) K 1 := by
      rw [← CompatibilityTheory.MvPolynomial.coeff_map, hQB, hQm₀, map_one]
    exact Subtype.val_injective h
  have h2 := congrArg (MvPolynomial.coeff m₀) hzero
  rw [CompatibilityTheory.MvPolynomial.coeff_map, h1, map_one, CompatibilityTheory.MvPolynomial.coeff_zero] at h2
  exact one_ne_zero h2

theorem main
    [Algebra (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : A.comap (algebraMap K L),
      algebraMap (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩) :
    Algebra.trdeg (IsLocalRing.ResidueField (A.comap (algebraMap K L)))
        (IsLocalRing.ResidueField A) ≤ Algebra.trdeg K L := by
  classical
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_

  choose y hy using fun i : s.1 => IsLocalRing.residue_surjective (R := A) (i : IsLocalRing.ResidueField A)
  have hind : AlgebraicIndependent (IsLocalRing.ResidueField (B K A))
      (fun i : s.1 => IsLocalRing.residue A (y i)) := by
    have : (fun i : s.1 => IsLocalRing.residue A (y i)) = fun i : s.1 => (i : IsLocalRing.ResidueField A) :=
      funext hy
    rw [this]
    exact s.2
  have hK := algebraicIndependent_lift K A hcompat y hind
  exact hK.cardinalMk_le_trdeg

end ValuationSubring.ResidueTrdeg
p2m_reactivate "FermatProofs.S_ValuationSubring_trdeg_residueField_le_trdeg.ValuationSubring FermatProofs.S_ValuationSubring_trdeg_residueField_le_trdeg.ValuationSubring.ResidueTrdeg"
p2m_reactivate "FermatProofs.S_ValuationSubring_trdeg_residueField_le_trdeg.ValuationSubring"

theorem solution
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)
    [Algebra (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : A.comap (algebraMap K L),
      algebraMap (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩) :
    Algebra.trdeg (IsLocalRing.ResidueField (A.comap (algebraMap K L)))
        (IsLocalRing.ResidueField A) ≤ Algebra.trdeg K L :=
  ValuationSubring.ResidueTrdeg.main K A hcompat
end S_ValuationSubring_trdeg_residueField_le_trdeg
end FermatProofs
end
section

set_option autoImplicit false

theorem ValuationSubring.trdeg_residueField_le_trdeg
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)
    [Algebra (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : A.comap (algebraMap K L),
      algebraMap (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩) :
    Algebra.trdeg (IsLocalRing.ResidueField (A.comap (algebraMap K L)))
        (IsLocalRing.ResidueField A) ≤ Algebra.trdeg K L := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_trdeg_residueField_le_trdeg.solution
end
section
namespace FermatProofs.S_ValuationSubring_le_trdeg_residueField_comap_of_le_trdeg_residueField

set_option autoImplicit false

universe u

open Cardinal

namespace CardinalPredInequality

theorem cardinal_pred_le_of_add_le (a b c : Cardinal.{u}) (nK nL : ℕ)
    (h1 : ((nL - 1 : ℕ) : Cardinal) ≤ a + b) (h2 : b ≤ c) (h3 : (nK : Cardinal) + c ≤ nL) :
    ((nK - 1 : ℕ) : Cardinal) ≤ a := by
  rcases lt_or_ge a ℵ₀ with ha | ha
  · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp ha
    have hc : c < ℵ₀ := lt_of_le_of_lt (le_trans (self_le_add_left c (nK : Cardinal)) h3) Cardinal.natCast_lt_aleph0
    obtain ⟨c', rfl⟩ := Cardinal.lt_aleph0.mp hc
    have hb : b < ℵ₀ := lt_of_le_of_lt h2 Cardinal.natCast_lt_aleph0
    obtain ⟨b', rfl⟩ := Cardinal.lt_aleph0.mp hb
    rw [← Nat.cast_add, Nat.cast_le] at h1 h3
    rw [Nat.cast_le] at h2 ⊢
    omega
  · exact le_trans Cardinal.natCast_lt_aleph0.le ha

end CardinalPredInequality

open CardinalPredInequality in
theorem solution
    {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L]
    (A : ValuationSubring L) (hk : ∀ x : k, algebraMap k L x ∈ A)
    (nK nL : ℕ) (hK : Algebra.trdeg k K = nK) (hL : Algebra.trdeg k L = nL)
    (hA : letI : Algebra k (IsLocalRing.ResidueField A) :=
        ((IsLocalRing.residue A).comp ((algebraMap k L).codRestrict A.toSubring hk)).toAlgebra
      ((nL - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A)) :
    letI O : ValuationSubring K := A.comap (algebraMap K L)
    letI hkO : ∀ x : k, algebraMap k K x ∈ O := fun x => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hk x
    letI : Algebra k (IsLocalRing.ResidueField O) :=
      ((IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hkO)).toAlgebra
    ((nK - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O) := by

  let O : ValuationSubring K := A.comap (algebraMap K L)
  have hkO : ∀ x : k, algebraMap k K x ∈ O := fun x => by
    show algebraMap k K x ∈ A.comap (algebraMap K L)
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hk x
  let f : O →+* A := ((algebraMap K L).comp O.toSubring.subtype).codRestrict A.toSubring
    (fun o => ValuationSubring.mem_comap.mp o.2)
  have hf : ∀ o : O, (f o : L) = algebraMap K L (o : K) := fun o => rfl
  haveI : IsLocalHom f := by
    constructor
    intro o ho
    obtain ⟨u, hu⟩ := ho
    have hne : (o : K) ≠ 0 := by
      intro h0
      have : (f o : L) = 0 := by rw [hf, h0, map_zero]
      exact (u.ne_zero) (by rw [hu]; exact Subtype.ext this)
    have hinvA : algebraMap K L (o : K)⁻¹ ∈ A := by
      have h1 : ((u : A) : L) * (((u⁻¹ : Aˣ) : A) : L) = 1 := congrArg Subtype.val u.mul_inv
      have h2 : (((u⁻¹ : Aˣ) : A) : L) = ((u : A) : L)⁻¹ := (eq_inv_of_mul_eq_one_right h1)
      rw [map_inv₀, ← hf, ← hu, ← h2]
      exact ((u⁻¹ : Aˣ) : A).2
    have hinvO : (o : K)⁻¹ ∈ O := ValuationSubring.mem_comap.mpr hinvA
    exact isUnit_iff_exists_inv.mpr ⟨⟨(o : K)⁻¹, hinvO⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) :=
    (IsLocalRing.ResidueField.map f).toAlgebra
  have hcompat : ∀ b : O,
      algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) (IsLocalRing.residue _ b) =
        IsLocalRing.residue A ⟨algebraMap K L (b : K), ValuationSubring.mem_comap.mp b.2⟩ := fun b =>
    IsLocalRing.ResidueField.map_residue f b
  have h5 := ValuationSubring.trdeg_residueField_le_trdeg A hcompat

  letI iA : Algebra k (IsLocalRing.ResidueField A) :=
    ((IsLocalRing.residue A).comp ((algebraMap k L).codRestrict A.toSubring hk)).toAlgebra
  letI iO : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hkO)).toAlgebra
  haveI : IsScalarTower k (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    show IsLocalRing.residue A ⟨algebraMap k L x, hk x⟩ =
      IsLocalRing.ResidueField.map f (IsLocalRing.residue O ⟨algebraMap k K x, hkO x⟩)
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    apply Subtype.ext
    show algebraMap k L x = algebraMap K L (algebraMap k K x)
    exact IsScalarTower.algebraMap_apply k K L x
  haveI : FaithfulSMul k (IsLocalRing.ResidueField O) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k (IsLocalRing.ResidueField O)).injective
  haveI : FaithfulSMul (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A)).injective
  haveI : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr (algebraMap K L).injective
  have hadd : Algebra.trdeg k (IsLocalRing.ResidueField O) +
      Algebra.trdeg (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField A) =
        Algebra.trdeg k (IsLocalRing.ResidueField A) :=
    trdeg_add_eq k (IsLocalRing.ResidueField O)
  have hKL : Algebra.trdeg k K + Algebra.trdeg K L ≤ Algebra.trdeg k L := trdeg_add_le
  rw [hK, hL] at hKL
  rw [← hadd] at hA
  exact cardinal_pred_le_of_add_le _ _ _ nK nL hA h5 hKL
end S_ValuationSubring_le_trdeg_residueField_comap_of_le_trdeg_residueField
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ValuationSubring.le_trdeg_residueField_comap_of_le_trdeg_residueField
    {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L]
    (A : ValuationSubring L) (hk : ∀ x : k, algebraMap k L x ∈ A)
    (nK nL : ℕ) (hK : Algebra.trdeg k K = nK) (hL : Algebra.trdeg k L = nL)
    (hA : letI : Algebra k (IsLocalRing.ResidueField A) :=
        ((IsLocalRing.residue A).comp ((algebraMap k L).codRestrict A.toSubring hk)).toAlgebra
      ((nL - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A)) :
    letI O : ValuationSubring K := A.comap (algebraMap K L)
    letI hkO : ∀ x : k, algebraMap k K x ∈ O := fun x => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hk x
    letI : Algebra k (IsLocalRing.ResidueField O) :=
      ((IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hkO)).toAlgebra
    ((nK - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_le_trdeg_residueField_comap_of_le_trdeg_residueField.solution
end
section
namespace FermatProofs.S_ValuationSubring_exists_algebraicIndependent_residue_of_le_trdeg

set_option autoImplicit false

universe u v

theorem solution
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ}
    (hd :
      letI : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      (d : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O)) :
    ∃ (g : Fin d → K) (hg : ∀ i, g i ∈ O),
      letI : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩) := by
  classical
  letI instAlg : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra

  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k (IsLocalRing.ResidueField O)
  have hcard : (d : Cardinal) ≤ Cardinal.mk ι := by rw [hx.cardinalMk_eq_trdeg]; exact hd

  have hemb : Nonempty (Fin d ↪ ι) := by
    rw [← Cardinal.lift_mk_le']
    simpa using hcard
  obtain ⟨e⟩ := hemb
  have hind : AlgebraicIndependent k (x ∘ e) := hx.1.comp e e.injective

  have hl : ∀ i, ∃ y : ↥O, IsLocalRing.residue ↥O y = x (e i) := fun i => IsLocalRing.residue_surjective _
  choose gO hgO using hl
  refine ⟨fun i => (gO i : K), fun i => (gO i).2, ?_⟩
  have : (fun i => IsLocalRing.residue ↥O ⟨(gO i : K), (gO i).2⟩) = x ∘ e := funext fun i => hgO i
  rw [this]
  exact hind
end S_ValuationSubring_exists_algebraicIndependent_residue_of_le_trdeg
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem ValuationSubring.exists_algebraicIndependent_residue_of_le_trdeg
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ}
    (hd :
      letI : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      (d : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O)) :
    ∃ (g : Fin d → K) (hg : ∀ i, g i ∈ O),
      letI : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩) := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_exists_algebraicIndependent_residue_of_le_trdeg.solution
end
section
namespace FermatProofs.S_ValuationSubring_eq_zero_of_valuation_eval2_lt_one

set_option autoImplicit false

universe u v

theorem solution
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ} (g : Fin d → K) (hg : ∀ i, g i ∈ O)
    (hind :
      letI : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩))
    (Q : MvPolynomial (Fin d) k) (hQ : O.valuation (Q.eval₂ c g) < 1) : Q = 0 := by
  classical
  letI instAlg : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
  let cO : k →+* ↥O := c.codRestrict O.toSubring hc
  let gO : Fin d → ↥O := fun j => ⟨g j, hg j⟩
  have hev : Q.eval₂ c g = algebraMap ↥O K (Q.eval₂ cO gO) := by
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [hev] at hQ
  have hmem : Q.eval₂ cO gO ∈ IsLocalRing.maximalIdeal ↥O := (O.valuation_lt_one_iff _).mpr hQ
  have hres : IsLocalRing.residue ↥O (Q.eval₂ cO gO) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
  rw [MvPolynomial.eval₂_comp_left] at hres
  rw [algebraicIndependent_iff] at hind
  apply hind Q
  rw [MvPolynomial.aeval_def]
  exact hres
end S_ValuationSubring_eq_zero_of_valuation_eval2_lt_one
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem ValuationSubring.eq_zero_of_valuation_eval2_lt_one
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ} (g : Fin d → K) (hg : ∀ i, g i ∈ O)
    (hind :
      letI : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩))
    (Q : MvPolynomial (Fin d) k) (hQ : O.valuation (Q.eval₂ c g) < 1) : Q = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_ValuationSubring_eq_zero_of_valuation_eval2_lt_one.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace StalkValuationSubring₂

variable {k : Type u} [Field k]

noncomputable def stalkValuationSubring (V : Scheme.{u}) [IsIntegral V] (z : V) [ValuationRing (V.presheaf.stalk z)] :
    ValuationSubring V.functionField where
  toSubring := (algebraMap (V.presheaf.stalk z) V.functionField).range
  mem_or_inv_mem' x := by
    rcases ValuationRing.isInteger_or_isInteger (V.presheaf.stalk z) x with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem mem_stalkValuationSubring_iff (V : Scheme.{u}) [IsIntegral V] (z : V) [ValuationRing (V.presheaf.stalk z)]
    (x : V.functionField) :
    x ∈ stalkValuationSubring V z ↔ ∃ r : V.presheaf.stalk z, algebraMap _ V.functionField r = x := Iff.rfl

theorem valuationRing_of_ringKrullDim_eq_one {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (h1 : ringKrullDim R = 1) (hn : IsIntegrallyClosed R) : ValuationRing R := by
  have hnf : ¬ IsField R := by
    intro hF
    have := ringKrullDim_eq_zero_of_isField hF
    rw [h1] at this; exact one_ne_zero this
  haveI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [h1]; exact le_rfl)
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf
  have h4 : IsIntegrallyClosed R ∧ ∃! P : Ideal R, P ≠ ⊥ ∧ P.IsPrime :=
    ⟨hn, IsLocalRing.maximalIdeal R, ⟨hm, inferInstance⟩,
      fun P hP => IsLocalRing.eq_maximalIdeal (hP.2.isMaximal_of_ne_bot hP.1)⟩
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 4 2).mp h4

end StalkValuationSubring₂

namespace StalkValuationSubring₂

theorem specializes_genericPoint_of_denseRange {V Y : Scheme.{u}} [IsIntegral V] [IsIntegral Y] (α : V ⟶ Y)
    (hdom : DenseRange α.base) : α.base (genericPoint V) ⤳ genericPoint Y := by
  have h := (genericPoint_spec V).image α.continuous
  have hcl : closure (α.base '' (Set.univ : Set V)) = (⊤ : Set Y) := by
    rw [Set.image_univ, hdom.closure_range, Set.top_eq_univ]
  rw [hcl] at h
  have : α.base (genericPoint V) = genericPoint Y := h.eq (genericPoint_spec Y)
  rw [this]

noncomputable def functionFieldPullback {V Y : Scheme.{u}} [IsIntegral V] [IsIntegral Y] (α : V ⟶ Y) (hdom : DenseRange α.base) :
    Y.functionField ⟶ V.functionField :=
  Y.presheaf.stalkSpecializes (specializes_genericPoint_of_denseRange α hdom) ≫ α.stalkMap (genericPoint V)

theorem functionFieldPullback_comp_algebraMap {V Y : Scheme.{u}} [IsIntegral V] [IsIntegral Y] (α : V ⟶ Y)
    (hdom : DenseRange α.base) (z : V) (s : Y.presheaf.stalk (α.base z)) :
    (functionFieldPullback α hdom).hom (algebraMap (Y.presheaf.stalk (α.base z)) Y.functionField s) =
      algebraMap (V.presheaf.stalk z) V.functionField ((α.stalkMap z).hom s) := by
  simp only [functionFieldPullback, RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply]
  have hz : genericPoint V ⤳ z := genericPoint_specializes z
  have h1 : Y.presheaf.stalkSpecializes (genericPoint_specializes (α.base z)) ≫
      Y.presheaf.stalkSpecializes (specializes_genericPoint_of_denseRange α hdom) =
      Y.presheaf.stalkSpecializes (hz.map α.continuous) :=
    TopCat.Presheaf.stalkSpecializes_comp _ _ _
  have h2 := Scheme.Hom.stalkSpecializes_stalkMap α (genericPoint V) z hz

  have := congrArg (fun φ => φ.hom s) (show
    Y.presheaf.stalkSpecializes (genericPoint_specializes (α.base z)) ≫
      Y.presheaf.stalkSpecializes (specializes_genericPoint_of_denseRange α hdom) ≫ α.stalkMap (genericPoint V) =
      α.stalkMap z ≫ V.presheaf.stalkSpecializes hz from by rw [← Category.assoc, h1, h2])
  simpa using this

end StalkValuationSubring₂

namespace DivisorialValuationTrdeg

variable {k : Type u} [Field k]

noncomputable def c {Y : Scheme.{u}} [IsIntegral Y] (fY : Y ⟶ Spec (.of k)) : k →+* Y.functionField :=
  (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
    (fY.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

theorem c_eq_algebraMap_germ {Y : Scheme.{u}} [IsIntegral Y] (fY : Y ⟶ Spec (.of k)) (y : Y) (x : k) :
    c fY x = algebraMap (Y.presheaf.stalk y) Y.functionField
      ((Y.presheaf.germ ⊤ y trivial).hom (fY.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom x))) := by
  change (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom _ =
    (Y.presheaf.stalkSpecializes (genericPoint_specializes y)).hom ((Y.presheaf.germ ⊤ y trivial).hom _)
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  rfl

theorem germ_genericPoint_eq_algebraMap_germ {Y : Scheme.{u}} [IsIntegral Y] (fY : Y ⟶ Spec (.of k))
    (y : Y) (x : k) :
    (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom (fY.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom x)) =
      algebraMap (Y.presheaf.stalk y) Y.functionField
        ((Y.presheaf.germ ⊤ y trivial).hom (fY.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom x))) :=
  c_eq_algebraMap_germ fY y x

theorem functionFieldPullback_c {V Y : Scheme.{u}} [IsIntegral V] [IsIntegral Y] (fV : V ⟶ Spec (.of k))
    (fY : Y ⟶ Spec (.of k)) (α : V ⟶ Y) (hα : α ≫ fY = fV) (hdom : DenseRange α.base) (x : k) :
    (StalkValuationSubring₂.functionFieldPullback α hdom).hom (c fY x) = c fV x := by
  change (Y.presheaf.stalkSpecializes (StalkValuationSubring₂.specializes_genericPoint_of_denseRange α hdom) ≫
      α.stalkMap (genericPoint V)).hom
      ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom (fY.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom x))) =
    (V.presheaf.germ ⊤ (genericPoint V) trivial).hom (fV.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom x))
  rw [CommRingCat.hom_comp, RingHom.comp_apply, TopCat.Presheaf.germ_stalkSpecializes_apply,
    Scheme.Hom.germ_stalkMap_apply, ← hα, Scheme.Hom.comp_appTop]
  rfl

theorem functionFieldPullback_comp_c {V Y : Scheme.{u}} [IsIntegral V] [IsIntegral Y] (fV : V ⟶ Spec (.of k))
    (fY : Y ⟶ Spec (.of k)) (α : V ⟶ Y) (hα : α ≫ fY = fV) (hdom : DenseRange α.base) :
    (StalkValuationSubring₂.functionFieldPullback α hdom).hom.comp (c fY) = c fV :=
  RingHom.ext (functionFieldPullback_c fV fY α hα hdom)

end DivisorialValuationTrdeg

namespace DivisorialValuationTrdeg

variable {k : Type u} [Field k]

theorem trdeg_eq_of_isFractionRing (k A K : Type u) [Field k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K] :
    Algebra.trdeg k K = Algebra.trdeg k A := by
  haveI : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  haveI : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).mpr (IsFractionRing.injective A K)
  haveI : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have h := trdeg_add_eq k A (A := K)
  rw [trdeg_eq_zero (R := A) (A := K), add_zero] at h
  exact h.symm

theorem exists_nat_trdeg_functionField {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    letI : Algebra k X.functionField := (c f).toAlgebra
    ∃ n : ℕ, Algebra.trdeg k X.functionField = n ∧ topologicalKrullDim X = (n : WithBot ℕ∞) := by
  letI algK : Algebra k X.functionField := (c f).toAlgebra
  show ∃ n : ℕ, Algebra.trdeg k X.functionField = n ∧ topologicalKrullDim X = (n : WithBot ℕ∞)

  obtain ⟨_, ⟨U, hU, rfl⟩, hζU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  haveI : Nonempty U := ⟨⟨_, hζU⟩⟩
  have hle : U ≤ f ⁻¹ᵁ ⊤ := le_top
  let ι0 := (Scheme.ΓSpecIso (.of k)).inv
  letI algA : Algebra k Γ(X, U) := (ι0 ≫ f.appLE ⊤ U hle).hom.toAlgebra
  haveI : Algebra.FiniteType k Γ(X, U) := by
    have hft : RingHom.FiniteType (f.appLE ⊤ U hle).hom :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (f := f)
        (inferInstance : LocallyOfFiniteType f) ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ hle
    have hft0 : RingHom.FiniteType ι0.hom :=
      RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso ι0).2
    exact hft.comp hft0
  haveI : IsScalarTower k Γ(X, U) X.functionField := IsScalarTower.of_algebraMap_eq (fun x => by
    change (X.presheaf.germ ⊤ (genericPoint X) trivial).hom (f.appTop.hom (ι0.hom x)) =
      X.presheaf.germ U (genericPoint X) _ ((f.app ⊤ ≫ X.presheaf.map (homOfLE hle).op) (ι0 x))
    rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    rfl)
  haveI : IsFractionRing Γ(X, U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have htr : Algebra.trdeg k X.functionField = Algebra.trdeg k Γ(X, U) :=
    trdeg_eq_of_isFractionRing k Γ(X, U) X.functionField
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := k) (S := Γ(X, U)))
  refine ⟨n, htr.trans hn, ?_⟩
  rw [AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral f hU ⟨_, hζU⟩,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k Γ(X, U), hn, Cardinal.toENat_nat]
  rfl

theorem trdeg_residueField_stalk_eq {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (z : X) (hz : ringKrullDim (X.presheaf.stalk z) = 1)
    (n : ℕ) (hX : topologicalKrullDim X = (n : WithBot ℕ∞)) :
    letI : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk z)) :=
      ((IsLocalRing.residue _).comp ((X.presheaf.germ ⊤ z trivial).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra
    Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z)) = (n - 1 : ℕ) := by
  letI alg : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk z)) :=
    ((IsLocalRing.residue _).comp ((X.presheaf.germ ⊤ z trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra
  show Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z)) = (n - 1 : ℕ)
  have hL1 : (Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) : WithBot ℕ∞) =
      topologicalKrullDim ↥(closure ({z} : Set X)) :=
    AlgebraicGeometry.toENat_trdeg_residueField_eq_topologicalKrullDim_closure f z
  have hcd := AlgebraicGeometry.ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral f z
  rw [hz, hX, ← hL1] at hcd

  have h1 : (1 : WithBot ℕ∞) + Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) =
      ((n : ℕ∞) : WithBot ℕ∞) := hcd
  have h2 : (1 : ℕ∞) + Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) = n := by
    exact_mod_cast h1
  have h3 : Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) = (n - 1 : ℕ) := by
    have hfin : Cardinal.toENat (Algebra.trdeg k (IsLocalRing.ResidueField (X.presheaf.stalk z))) ≠ ⊤ := by
      intro ht; rw [ht] at h2; exact (ENat.coe_ne_top n) (by simpa using h2.symm)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hm] at h2 ⊢
    have : 1 + m = n := by exact_mod_cast h2
    congr 1
    omega
  exact Cardinal.toENat_eq_natCast.mp h3

end DivisorialValuationTrdeg

namespace StalkValuationSubring₂

theorem core {V Y : Scheme.{u}} (k : Type u) [Field k] (fV : V ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral V] [IsIntegral Y] (α : V ⟶ Y) (hdom : DenseRange α.base)
    (z : V) [ValuationRing (V.presheaf.stalk z)]
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base z)) ≠ 0) :
    ∃ (O : ValuationSubring Y.functionField) (_ : O ≠ ⊤) (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap O Y.functionField)) ≫ ℓ₀ = Y.fromSpecStalk (genericPoint Y))
      (φ : CommRingCat.of O ⟶ V.presheaf.stalk z),
      IsLocalHom φ.hom ∧ Spec.map φ ≫ ℓ₀ = V.fromSpecStalk z ≫ α ∧

      O = (stalkValuationSubring V z).comap (functionFieldPullback α hdom).hom := by
  classical
  set y := α.base z with hy
  let K := Y.functionField
  let L := V.functionField
  let R := V.presheaf.stalk z
  let S := Y.presheaf.stalk y
  let ψ : K →+* L := (functionFieldPullback α hdom).hom
  let A : ValuationSubring L := stalkValuationSubring V z
  let O : ValuationSubring K := A.comap ψ

  have hSO : ∀ s : S, algebraMap S K s ∈ O := fun s => by
    rw [ValuationSubring.mem_comap]
    show ψ (algebraMap S K s) ∈ A
    rw [show ψ (algebraMap S K s) = algebraMap R L ((α.stalkMap z).hom s) from functionFieldPullback_comp_algebraMap α hdom z s]
    exact ⟨_, rfl⟩
  let σ : S →+* O := (algebraMap S K).codRestrict O.toSubring hSO

  have hinjRL : Function.Injective (algebraMap R L) := IsFractionRing.injective R L
  let eA : R ≃+* A := RingEquiv.ofBijective (algebraMap R L).rangeRestrict
    ⟨fun a b h => hinjRL (congrArg Subtype.val h), (algebraMap R L).rangeRestrict_surjective⟩

  let ρ : O →+* A := ψ.restrict O.toSubring A.toSubring (fun a ha => ValuationSubring.mem_comap.mp ha)
  let φ : O →+* R := eA.symm.toRingHom.comp ρ
  have hφval : ∀ a : O, algebraMap R L (φ a) = ψ (a : K) := fun a => by
    show ((eA (eA.symm (ρ a))) : L) = ψ a
    rw [RingEquiv.apply_symm_apply]; rfl
  have hφσ : ∀ s : S, φ (σ s) = (α.stalkMap z).hom s := fun s =>
    hinjRL (by rw [hφval]; exact functionFieldPullback_comp_algebraMap α hdom z s)

  have hφloc : IsLocalHom φ := by
    constructor
    intro a ha

    have hAunit : IsUnit (ρ a) := by
      have := ha.map eA.toRingHom
      simpa [φ] using this
    have ha0 : (a : K) ≠ 0 := by
      rintro h0
      apply hAunit.ne_zero
      ext; show ψ a = 0; rw [h0, map_zero]
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hAunit
    have hbv : (b : L) = (ψ a)⁻¹ := by
      have : ψ a * (b : L) = 1 := by simpa [ρ] using congrArg Subtype.val hb
      exact (eq_inv_of_mul_eq_one_right this)
    have hinvA : (ψ a)⁻¹ ∈ A := hbv ▸ b.2
    have hinvO : (a : K)⁻¹ ∈ O := by
      rw [ValuationSubring.mem_comap, map_inv₀]; exact hinvA
    exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinvO⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

  have hO : O ≠ ⊤ := by

    have hSnf : ¬ IsField S := fun hF => hnd (ringKrullDim_eq_zero_of_isField hF)
    have hmS : IsLocalRing.maximalIdeal S ≠ ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hSnf
    obtain ⟨s, hsm, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmS
    have hsu : ¬ IsUnit (σ s) := by
      intro hu
      have h1 : IsUnit (φ (σ s)) := hu.map φ
      rw [hφσ] at h1
      have h2 : IsUnit s := (isUnit_map_iff (α.stalkMap z).hom s).mp h1
      exact hsm (by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h2) |> fun h => h
    have hs0' : ((σ s : O) : K) ≠ 0 := by
      show algebraMap S K s ≠ 0
      exact fun h => hs0 (IsFractionRing.injective S K (by rw [h, map_zero]))
    intro htop
    apply hsu
    have hinv : ((σ s : O) : K)⁻¹ ∈ O := by
      have : ∀ x : K, x ∈ O := fun x => by rw [htop]; trivial
      exact this _
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hs0')⟩

  let ℓ₀ : Spec (CommRingCat.of O) ⟶ Y := Spec.map (CommRingCat.ofHom σ) ≫ Y.fromSpecStalk y
  have hℓ₀ : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ ℓ₀ = Y.fromSpecStalk (genericPoint Y) := by
    simp only [ℓ₀, ← Spec.map_comp_assoc]
    have : CommRingCat.ofHom σ ≫ CommRingCat.ofHom (algebraMap O K) =
        Y.presheaf.stalkSpecializes (genericPoint_specializes y) := by
      ext s; rfl
    rw [this, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫ ℓ₀ = V.fromSpecStalk z ≫ α := by
    simp only [ℓ₀, ← Spec.map_comp_assoc]
    have : CommRingCat.ofHom σ ≫ CommRingCat.ofHom φ = α.stalkMap z := by
      ext s; exact hφσ s
    rw [this, Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact ⟨O, hO, ℓ₀, hℓ₀, CommRingCat.ofHom φ, hφloc, hφ, rfl⟩

end StalkValuationSubring₂

open DivisorialValuationTrdeg in
open StalkValuationSubring₂ in
theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (O : ValuationSubring Y.functionField) (_ : O ≠ ⊤) (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap O Y.functionField)) ≫ ℓ₀ = Y.fromSpecStalk (genericPoint Y))
      (d : ℕ) (_ : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim Y)
      (g : Fin d → Y.functionField) (_ : ∀ i, g i ∈ O)
      (_ : ∀ Q : MvPolynomial (Fin d) k,
        O.valuation (Q.eval₂ ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
          (fY.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0)
      (φ : CommRingCat.of O ⟶ X.presheaf.stalk z),
      IsLocalHom φ.hom ∧ Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α := by
  classical
  haveI : Nonempty ↥(U : Scheme.{u}) := ⟨⟨z, hzU⟩⟩
  haveI : IsIntegral (U : Scheme.{u}) := inferInstance

  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian fX
  haveI hiso : IsIso (U.ι.stalkMap (⟨z, hzU⟩ : ↥(U : Scheme.{u}))) := inferInstance
  let e : X.presheaf.stalk z ≅ (U : Scheme.{u}).presheaf.stalk (⟨z, hzU⟩ : ↥(U : Scheme.{u})) := @asIso _ _ _ _ (U.ι.stalkMap (⟨z, hzU⟩ : ↥(U : Scheme.{u}))) hiso
  haveI : IsLocallyNoetherian (U : Scheme.{u}) := inferInstance
  haveI : IsNoetherianRing ((U : Scheme.{u}).presheaf.stalk (⟨z, hzU⟩ : ↥(U : Scheme.{u}))) := inferInstance
  haveI : ValuationRing ((U : Scheme.{u}).presheaf.stalk (⟨z, hzU⟩ : ↥(U : Scheme.{u}))) := by
    apply valuationRing_of_ringKrullDim_eq_one
    · rw [← hz₁]; exact (ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv).symm
    · haveI := hzn; exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv
  have hnd' : ringKrullDim (Y.presheaf.stalk (α.base (⟨z, hzU⟩ : ↥(U : Scheme.{u})))) ≠ 0 := hnd
  obtain ⟨O, hO, ℓ₀, hℓ₀, φ, hφloc, hφ, hOeq⟩ := core k (U.ι ≫ fX) fY α hdom (⟨z, hzU⟩ : ↥(U : Scheme.{u})) hnd'

  obtain ⟨d, hd, g, hg, hind⟩ : ∃ (d : ℕ) (_ : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim Y)
      (g : Fin d → Y.functionField) (_ : ∀ i, g i ∈ O),
      ∀ Q : MvPolynomial (Fin d) k,
        O.valuation (Q.eval₂ ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
          (fY.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0 := by

    let cK : k →+* Y.functionField := DivisorialValuationTrdeg.c fY
    let cL : k →+* (U : Scheme.{u}).functionField := DivisorialValuationTrdeg.c (U.ι ≫ fX)
    letI algK : Algebra k Y.functionField := cK.toAlgebra
    letI algL : Algebra k (U : Scheme.{u}).functionField := cL.toAlgebra
    letI algKL : Algebra Y.functionField (U : Scheme.{u}).functionField := (functionFieldPullback α hdom).hom.toAlgebra
    haveI : IsScalarTower k Y.functionField (U : Scheme.{u}).functionField :=
      IsScalarTower.of_algebraMap_eq (fun x => (DivisorialValuationTrdeg.functionFieldPullback_c (U.ι ≫ fX) fY α hα hdom x).symm)
    obtain ⟨nY, hnY, hdimY⟩ := DivisorialValuationTrdeg.exists_nat_trdeg_functionField (k := k) fY
    obtain ⟨nV, hnV, hdimV⟩ := DivisorialValuationTrdeg.exists_nat_trdeg_functionField (k := k) (U.ι ≫ fX)

    let A : ValuationSubring (U : Scheme.{u}).functionField := stalkValuationSubring (U : Scheme.{u}) (⟨z, hzU⟩ : ↥(U : Scheme.{u}))
    have hkA : ∀ x : k, algebraMap k (U : Scheme.{u}).functionField x ∈ A := fun x => by
      show cL x ∈ A
      rw [show cL x = _ from DivisorialValuationTrdeg.c_eq_algebraMap_germ (U.ι ≫ fX) (⟨z, hzU⟩ : ↥(U : Scheme.{u})) x]
      exact ⟨_, rfl⟩

    have hz1' : ringKrullDim ((U : Scheme.{u}).presheaf.stalk (⟨z, hzU⟩ : ↥(U : Scheme.{u}))) = 1 := by
      rw [← hz₁]; exact (ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv).symm
    have hA : letI : Algebra k (IsLocalRing.ResidueField A) :=
        ((IsLocalRing.residue A).comp ((algebraMap k (U : Scheme.{u}).functionField).codRestrict A.toSubring hkA)).toAlgebra
        ((nV - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A) := by

      let R := (U : Scheme.{u}).presheaf.stalk (⟨z, hzU⟩ : ↥(U : Scheme.{u}))
      have hinjRL : Function.Injective (algebraMap R (U : Scheme.{u}).functionField) := IsFractionRing.injective R _
      let eA : R ≃+* A := RingEquiv.ofBijective (algebraMap R (U : Scheme.{u}).functionField).rangeRestrict
        ⟨fun a b h => hinjRL (congrArg Subtype.val h), (algebraMap R (U : Scheme.{u}).functionField).rangeRestrict_surjective⟩
      let gR : k →+* R := (((U : Scheme.{u}).presheaf.germ ⊤ (⟨z, hzU⟩ : ↥(U : Scheme.{u})) trivial).hom.comp
        ((U.ι ≫ fX).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
      letI algR : Algebra k (IsLocalRing.ResidueField R) := ((IsLocalRing.residue R).comp gR).toAlgebra
      letI algA' : Algebra k (IsLocalRing.ResidueField A) :=
        ((IsLocalRing.residue A).comp ((algebraMap k (U : Scheme.{u}).functionField).codRestrict A.toSubring hkA)).toAlgebra
      have hA2 : Algebra.trdeg k (IsLocalRing.ResidueField R) = (nV - 1 : ℕ) :=
        DivisorialValuationTrdeg.trdeg_residueField_stalk_eq (k := k) (U.ι ≫ fX) (⟨z, hzU⟩ : ↥(U : Scheme.{u})) hz1' nV hdimV
      let eκ : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField A := IsLocalRing.ResidueField.mapEquiv eA
      have hcomm : ∀ x : k, eκ (algebraMap k (IsLocalRing.ResidueField R) x) = algebraMap k (IsLocalRing.ResidueField A) x := by
        intro x
        show IsLocalRing.ResidueField.mapEquiv eA (IsLocalRing.residue R (gR x)) =
          IsLocalRing.residue A ((algebraMap k (U : Scheme.{u}).functionField).codRestrict A.toSubring hkA x)
        have h1 : IsLocalRing.ResidueField.mapEquiv eA (IsLocalRing.residue R (gR x)) = IsLocalRing.residue A (eA (gR x)) := rfl
        rw [h1]
        congr 1
        apply Subtype.ext
        show algebraMap R (U : Scheme.{u}).functionField (gR x) = cL x
        exact (DivisorialValuationTrdeg.c_eq_algebraMap_germ (U.ι ≫ fX) (⟨z, hzU⟩ : ↥(U : Scheme.{u})) x).symm
      let eκa : IsLocalRing.ResidueField R ≃ₐ[k] IsLocalRing.ResidueField A := AlgEquiv.ofRingEquiv (f := eκ) hcomm
      show ((nV - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A)
      rw [← eκa.trdeg_eq, hA2]

    have hTR := ValuationSubring.le_trdeg_residueField_comap_of_le_trdeg_residueField A hkA nY nV hnY hnV hA

    have hnY1 : 1 ≤ nY := by
      by_contra hlt
      have h0 : nY = 0 := by omega
      have hcd := AlgebraicGeometry.ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral fY
        (α.base (⟨z, hzU⟩ : ↥(U : Scheme.{u})))
      rw [hdimY, h0] at hcd
      have ha : (0 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk (α.base (⟨z, hzU⟩ : ↥(U : Scheme.{u})))) :=
        ringKrullDim_nonneg_of_nontrivial
      have hb : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(closure ({α.base (⟨z, hzU⟩ : ↥(U : Scheme.{u}))} : Set Y)) := by
        haveI : Nonempty (TopologicalSpace.IrreducibleCloseds ↥(closure ({α.base (⟨z, hzU⟩ : ↥(U : Scheme.{u}))} : Set Y))) :=
          ⟨⟨closure {⟨_, subset_closure rfl⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
        exact Order.krullDim_nonneg
      apply hnd
      apply le_antisymm _ ha
      calc ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩))
          ≤ ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) +
              topologicalKrullDim ↥(closure ({α.base (⟨z, hzU⟩ : ↥(U : Scheme.{u}))} : Set Y)) :=
            le_add_of_nonneg_right hb
        _ = ((0 : ℕ) : WithBot ℕ∞) := hcd
        _ = 0 := by simp

    subst hOeq
    have hc : ∀ x : k, cK x ∈ A.comap (functionFieldPullback α hdom).hom := fun x => by
      rw [ValuationSubring.mem_comap]
      show (functionFieldPullback α hdom).hom (cK x) ∈ A
      rw [DivisorialValuationTrdeg.functionFieldPullback_c (U.ι ≫ fX) fY α hα hdom x]
      exact hkA x
    obtain ⟨g, hg, hgi⟩ := ValuationSubring.exists_algebraicIndependent_residue_of_le_trdeg cK
      (A.comap (functionFieldPullback α hdom).hom) hc (d := nY - 1) (by exact hTR)
    refine ⟨nY - 1, ?_, g, hg, fun Q hQ => ValuationSubring.eq_zero_of_valuation_eval2_lt_one cK _ hc g hg hgi Q hQ⟩
    rw [hdimY]; congr 1; exact_mod_cast Nat.sub_add_cancel hnY1
  refine ⟨O, hO, ℓ₀, hℓ₀, d, hd, g, hg, hind, φ ≫ e.inv, ?_, ?_⟩
  ·
    haveI := hφloc
    show IsLocalHom (e.inv.hom.comp φ.hom)
    exact RingHom.isLocalHom_comp _ _
  · rw [Spec.map_comp, Category.assoc, hφ]
    simp only [e, asIso_inv, Scheme.Opens.fromSpecStalkOfMem, Category.assoc]
end S_AlgebraicGeometry_exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (O : ValuationSubring Y.functionField) (_ : O ≠ ⊤) (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap O Y.functionField)) ≫ ℓ₀ = Y.fromSpecStalk (genericPoint Y))
      (d : ℕ) (_ : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim Y)
      (g : Fin d → Y.functionField) (_ : ∀ i, g i ∈ O)
      (_ : ∀ Q : MvPolynomial (Fin d) k,
        O.valuation (Q.eval₂ ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.comp
          (fY.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0)
      (φ : CommRingCat.of O ⟶ X.presheaf.stalk z),
      IsLocalHom φ.hom ∧ Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_opens_comp_eq_base_eq_of_isLocalHom

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem solution
    {X Y Y' : Scheme.{u}} (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (z : X) (hzU : z ∈ U)
    [X.IsGermInjectiveAt z]
    (β : Y' ⟶ Y) [LocallyOfFiniteType β]
    {O : Type u} [CommRing O] [IsLocalRing O]
    (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y) (ℓ : Spec (CommRingCat.of O) ⟶ Y') (hℓ : ℓ ≫ β = ℓ₀)
    (φ : CommRingCat.of O ⟶ X.presheaf.stalk z) [IsLocalHom φ.hom]
    (hφ : Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α) :
    ∃ (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U') (α' : (U' : Scheme.{u}) ⟶ Y'),
      α' ≫ β = X.homOfLE hU' ≫ α ∧ α'.base ⟨z, hzU'⟩ = ℓ.base (IsLocalRing.closedPoint O) := by

  haveI : (U : Scheme.{u}).IsGermInjectiveAt (⟨z, hzU⟩ : ↥U) := by
    have hzz : U.ι.base (⟨z, hzU⟩ : ↥U) = z := rfl
    exact (isGermInjectiveAt_iff_of_isOpenImmersion (f := U.ι) (x := (⟨z, hzU⟩ : ↥U))).mp (by rw [hzz]; infer_instance)

  let w : Spec ((U : Scheme.{u}).presheaf.stalk ⟨z, hzU⟩) ⟶ Y' := Spec.map (U.ι.stalkMap ⟨z, hzU⟩) ≫ Spec.map φ ≫ ℓ
  have hUfrom : Spec.map (U.ι.stalkMap ⟨z, hzU⟩) ≫ U.fromSpecStalkOfMem z hzU = (U : Scheme.{u}).fromSpecStalk ⟨z, hzU⟩ := by
    simp only [Scheme.Opens.fromSpecStalkOfMem, Spec.map_inv]
    exact IsIso.hom_inv_id_assoc _ _
  have hw : w ≫ β = (U : Scheme.{u}).fromSpecStalk ⟨z, hzU⟩ ≫ α := by
    simp only [w, Category.assoc, hℓ]
    erw [hφ, ← Category.assoc, hUfrom]
  obtain ⟨W, hzW, g, hg₁, hg₂⟩ := spread_out_of_isGermInjective' α β w hw
  have hzW' : z ∈ U.ι ''ᵁ W := (Scheme.Opens.mem_ι_image_iff (x := (⟨z, hzU⟩ : ↥U))).mpr hzW

  refine ⟨U.ι ''ᵁ W, Scheme.Opens.ι_image_le U W, hzW', (U.ι.isoImage W).inv ≫ g, ?_, ?_⟩
  · rw [Category.assoc, hg₂, ← Category.assoc]
    congr 1
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.isoImage_inv_ι, Scheme.homOfLE_ι]
  ·
    have hpt : ((U.ι.isoImage W).inv ≫ g).base ⟨z, hzW'⟩ = g.base ⟨⟨z, hzU⟩, hzW⟩ := by
      rw [Scheme.Hom.comp_apply]
      congr 1
      have h1 : ((U.ι.isoImage W).inv ≫ W.ι).base ⟨z, hzW'⟩ = ⟨z, hzU⟩ := by
        apply U.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Category.assoc, Scheme.Hom.isoImage_inv_ι]
        rfl
      apply W.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, h1]
      rfl
    rw [hpt]

    have h2 : g.base ⟨⟨z, hzU⟩, hzW⟩ = w.base (IsLocalRing.closedPoint _) := by
      have := congrArg (fun k => k.base (IsLocalRing.closedPoint ((U : Scheme.{u}).presheaf.stalk ⟨z, hzU⟩))) hg₁
      simp only [Scheme.Hom.comp_apply] at this
      rw [this]
      congr 1
      have h4 : (W.fromSpecStalkOfMem ⟨z, hzU⟩ hzW ≫ W.ι).base (IsLocalRing.closedPoint _) = ⟨z, hzU⟩ := by
        rw [Scheme.Opens.fromSpecStalkOfMem_ι]; exact Scheme.fromSpecStalk_closedPoint
      apply W.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, h4]
      rfl
    rw [h2]
    simp only [w, Scheme.Hom.comp_apply]
    congr 1
    have e1 : (Spec.map (U.ι.stalkMap ⟨z, hzU⟩)).base
        (IsLocalRing.closedPoint ((U : Scheme.{u}).presheaf.stalk ⟨z, hzU⟩)) = IsLocalRing.closedPoint (X.presheaf.stalk z) :=
      IsLocalRing.comap_closedPoint (U.ι.stalkMap ⟨z, hzU⟩).hom
    have e2 : (Spec.map φ).base (IsLocalRing.closedPoint (X.presheaf.stalk z)) = IsLocalRing.closedPoint O :=
      @IsLocalRing.comap_closedPoint _ _ _ _ _ _ φ.hom ‹_›
    rw [e1]
    exact e2
end S_AlgebraicGeometry_exists_opens_comp_eq_base_eq_of_isLocalHom
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.exists_opens_comp_eq_base_eq_of_isLocalHom
    {X Y Y' : Scheme.{u}} (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (z : X) (hzU : z ∈ U)
    [X.IsGermInjectiveAt z]
    (β : Y' ⟶ Y) [LocallyOfFiniteType β]
    {O : Type u} [CommRing O] [IsLocalRing O]
    (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y) (ℓ : Spec (CommRingCat.of O) ⟶ Y') (hℓ : ℓ ≫ β = ℓ₀)
    (φ : CommRingCat.of O ⟶ X.presheaf.stalk z) [IsLocalHom φ.hom]
    (hφ : Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α) :
    ∃ (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U') (α' : (U' : Scheme.{u}) ⟶ Y'),
      α' ≫ β = X.homOfLE hU' ≫ α ∧ α'.base ⟨z, hzU'⟩ = ℓ.base (IsLocalRing.closedPoint O) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_opens_comp_eq_base_eq_of_isLocalHom.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_morphismRestrict_of_isOpenImmersion_of_range_eq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem solution
    {P P' : Scheme.{u}} (β : P' ⟶ P) (U : P.Opens) (s : (U : Scheme.{u}) ⟶ P') [IsOpenImmersion s]
    (hsβ : s ≫ β = U.ι) (hsr : Set.range s.base = β.base ⁻¹' (U : Set P)) :
    IsIso (β ∣_ U) := by
  have hr : Set.range s.base = Set.range (β ⁻¹ᵁ U).ι.base := by
    rw [hsr, Scheme.Opens.range_ι]; rfl
  let e := IsOpenImmersion.isoOfRangeEq s (β ⁻¹ᵁ U).ι hr
  have he : e.hom ≫ (β ⁻¹ᵁ U).ι = s := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h1 : e.hom ≫ (β ∣_ U) = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, he, hsβ,
      Category.id_comp]
  have h2 : β ∣_ U = e.inv := by
    rw [← Category.id_comp (β ∣_ U), ← e.inv_hom_id, Category.assoc, h1, Category.comp_id]
  rw [h2]
  infer_instance
end S_AlgebraicGeometry_isIso_morphismRestrict_of_isOpenImmersion_of_range_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.isIso_morphismRestrict_of_isOpenImmersion_of_range_eq
    {P P' : Scheme.{u}} (β : P' ⟶ P) (U : P.Opens) (s : (U : Scheme.{u}) ⟶ P') [IsOpenImmersion s]
    (hsβ : s ≫ β = U.ι) (hsr : Set.range s.base = β.base ⁻¹' (U : Set P)) :
    IsIso (β ∣_ U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_morphismRestrict_of_isOpenImmersion_of_range_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (Y' : Scheme.{u}) (fY' : Y' ⟶ Spec (.of k)) (_ : IsIntegral Y') (_ : IsProper fY')
      (β : Y' ⟶ Y) (_ : β ≫ fY = fY') (W : Y.Opens) (_ : Dense (W : Set ↥Y)) (_ : IsIso (β ∣_ W))
      (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U')
      (α' : (U' : Scheme.{u}) ⟶ Y') (_ : α' ≫ β = X.homOfLE hU' ≫ α),
      ringKrullDim (Y'.presheaf.stalk (α'.base ⟨z, hzU'⟩)) = 1 := by

  obtain ⟨O, hO, ℓ₀, hℓ₀, d, hd, g, hgO, hind, φ, hφloc, hφ⟩ :=
    AlgebraicGeometry.exists_valuationSubring_functionField_of_ringKrullDim_stalk_eq_one fX fY U α hα hdom z hzU hz₁ hzn hnd

  haveI : LocallyOfFiniteType fY := inferInstance
  obtain ⟨Y', β, W, s, ℓ, y', hY'i, hβ, hWne, hs, hsβ, hsr, hℓβ, hℓy', hdim⟩ :=
    AlgebraicGeometry.exists_isProper_ringKrullDim_stalk_eq_one_of_valuationSubring_functionField k fY O hO ℓ₀ hℓ₀ d hd
      g hgO hind
  haveI := hY'i; haveI := hβ; haveI := hs

  haveI hβW : IsIso (β ∣_ W) := AlgebraicGeometry.isIso_morphismRestrict_of_isOpenImmersion_of_range_eq β W s hsβ hsr

  haveI : LocallyOfFiniteType β := inferInstance
  haveI : X.IsGermInjectiveAt z := inferInstance
  haveI : IsLocalHom φ.hom := hφloc
  obtain ⟨U', hU', hzU', α', hα'β, hα'z⟩ :=
    AlgebraicGeometry.exists_opens_comp_eq_base_eq_of_isLocalHom U α z hzU β ℓ₀ ℓ hℓβ φ hφ

  refine ⟨Y', β ≫ fY, hY'i, inferInstance, β, rfl, W, ?_, hβW, U', hU', hzU', α', hα'β, ?_⟩
  · exact W.2.dense hWne
  · rw [hα'z, hℓy']; exact hdim
end S_AlgebraicGeometry_exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType fX] [QuasiCompact fX] [IsIntegral Y] [IsProper fY]
    (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (hα : α ≫ fY = U.ι ≫ fX) (hdom : DenseRange α.base)
    (z : X) (hzU : z ∈ U) (hz₁ : ringKrullDim (X.presheaf.stalk z) = 1)
    (hzn : IsIntegrallyClosed (X.presheaf.stalk z))
    (hnd : ringKrullDim (Y.presheaf.stalk (α.base ⟨z, hzU⟩)) ≠ 0) :
    ∃ (Y' : Scheme.{u}) (fY' : Y' ⟶ Spec (.of k)) (_ : IsIntegral Y') (_ : IsProper fY')
      (β : Y' ⟶ Y) (_ : β ≫ fY = fY') (W : Y.Opens) (_ : Dense (W : Set ↥Y)) (_ : IsIso (β ∣_ W))
      (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U')
      (α' : (U' : Scheme.{u}) ⟶ Y') (_ : α' ≫ β = X.homOfLE hU' ≫ α),
      ringKrullDim (Y'.presheaf.stalk (α'.base ⟨z, hzU'⟩)) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian"

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw PartialAction RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent"
p2m_open "GoodReductionJacobian"
namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "Defined liftDom liftDom_ι act act_coe modelPoint modelPoint_coe Compatible hom_comp dom hom"
p2m_open "GoodReductionJacobian.PartialAction"
namespace BdryStable

section GroupLawAux

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)

theorem mul_val_congr {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of k)} (e : t = t')
    (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst e
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  rfl

theorem inv_val_congr {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of k)} (e : t = t')
    (x : SchemeHomOver t f) (x' : SchemeHomOver t' f) (hx : x.1 = x'.1) :
    (L.inv t x).1 = (L.inv t' x').1 := by
  subst e
  obtain rfl : x = x' := Subtype.ext hx
  rfl

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : L.mul t' (schemeHomOverComp ψ hψ (L.inv t x)) (schemeHomOverComp ψ hψ x) = L.one t' := by
    rw [← L.mul_natural, L.inv_mul_cancel, L.one_natural]
  exact (inv_eq_of_mul_eq_one_left h).symm

theorem inv_mul_cancel_left {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f) :
    L.mul t (L.inv t x) (L.mul t x y) = y := by
  rw [← L.mul_assoc, L.inv_mul_cancel, L.one_mul]

include L in

theorem geometricallyIrreducible [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G] :
    GeometricallyIrreducible f := by
  obtain ⟨G₀, i, L₀, hoi, -, -, hgi, -, hrange, -⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k L
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  haveI : IsIso i :=
    (isIso_iff_isOpenImmersion_and_epi_base i).mpr ⟨hoi, (TopCat.epi_iff_surjective _).mpr hsurj⟩
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible i f).mp hgi

end GroupLawAux

section Main

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f)
  {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) (hτ : τ ≫ f = D.ι ≫ p)
  {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
  [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
  (a : PartialAction k f p)

include hτ hτι in
theorem j_comp : (ι ≫ D.ι) ≫ p = V.ι ≫ f := by
  rw [Category.assoc, ← hτ, ← Category.assoc, hτι]

abbrev GV : Scheme.{u} := pullback (pullback.snd f p) (ι ≫ D.ι)

abbrev tGV : GV f p D ι ⟶ Spec (CommRingCat.of k) :=
  (pullback.fst (pullback.snd f p) (ι ≫ D.ι) ≫ pullback.fst f p) ≫ f

def γ₀ : SchemeHomOver (tGV f p D ι) f :=
  ⟨pullback.fst (pullback.snd f p) (ι ≫ D.ι) ≫ pullback.fst f p, rfl⟩

include hτ hτι in
theorem vG₀_over : (pullback.snd (pullback.snd f p) (ι ≫ D.ι) ≫ V.ι) ≫ f = tGV f p D ι := by
  have h1 : pullback.snd (pullback.snd f p) (ι ≫ D.ι) ≫ (ι ≫ D.ι) =
      pullback.fst (pullback.snd f p) (ι ≫ D.ι) ≫ pullback.snd f p := pullback.condition.symm
  calc (pullback.snd (pullback.snd f p) (ι ≫ D.ι) ≫ V.ι) ≫ f
      = pullback.snd (pullback.snd f p) (ι ≫ D.ι) ≫ (V.ι ≫ f) := Category.assoc _ _ _
    _ = pullback.snd (pullback.snd f p) (ι ≫ D.ι) ≫ ((ι ≫ D.ι) ≫ p) := by rw [j_comp f p D τ hτ ι hτι]
    _ = (pullback.snd (pullback.snd f p) (ι ≫ D.ι) ≫ (ι ≫ D.ι)) ≫ p := (Category.assoc _ _ _).symm
    _ = (pullback.fst (pullback.snd f p) (ι ≫ D.ι) ≫ pullback.snd f p) ≫ p := by rw [h1]
    _ = pullback.fst (pullback.snd f p) (ι ≫ D.ι) ≫ (pullback.fst f p ≫ f) := by
        rw [Category.assoc, ← pullback.condition]
    _ = tGV f p D ι := (Category.assoc _ _ _).symm

def vG₀ : SchemeHomOver (tGV f p D ι) f :=
  ⟨pullback.snd (pullback.snd f p) (ι ≫ D.ι) ≫ V.ι, vG₀_over f p D τ hτ ι hτι⟩

def v₀ : SchemeHomOver (tGV f p D ι) (V.ι ≫ f) :=
  ⟨pullback.snd (pullback.snd f p) (ι ≫ D.ι), by rw [← Category.assoc]; exact vG₀_over f p D τ hτ ι hτι⟩

def m₀ : SchemeHomOver (tGV f p D ι) f := L.mul _ (γ₀ f p D ι) (vG₀ f p D τ hτ ι hτι)

abbrev W : (GV f p D ι).Opens := (m₀ f L p D τ hτ ι hτι).1 ⁻¹ᵁ V

abbrev tW : ((W f L p D τ hτ ι hτι : (GV f p D ι).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of k) :=
  (W f L p D τ hτ ι hτι).ι ≫ tGV f p D ι

def γW : SchemeHomOver (tW f L p D τ hτ ι hτι) f := schemeHomOverComp (W f L p D τ hτ ι hτι).ι rfl (γ₀ f p D ι)
def vW : SchemeHomOver (tW f L p D τ hτ ι hτι) (V.ι ≫ f) := schemeHomOverComp (W f L p D τ hτ ι hτι).ι rfl (v₀ f p D τ hτ ι hτι)
def vGW : SchemeHomOver (tW f L p D τ hτ ι hτι) f := schemeHomOverComp (W f L p D τ hτ ι hτι).ι rfl (vG₀ f p D τ hτ ι hτι)

theorem range_Wι_m₀ : Set.range ((W f L p D τ hτ ι hτι).ι ≫ (m₀ f L p D τ hτ ι hτι).1) ⊆ Set.range V.ι := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact w.2

def wW : SchemeHomOver (tW f L p D τ hτ ι hτι) (V.ι ≫ f) :=
  ⟨IsOpenImmersion.lift V.ι _ (range_Wι_m₀ f L p D τ hτ ι hτι), by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, (m₀ f L p D τ hτ ι hτι).2]⟩

theorem restrictedMul_comp_inclusion₂ : (wW f L p D τ hτ ι hτι).1 ≫ V.ι = (W f L p D τ hτ ι hτι).ι ≫ (m₀ f L p D τ hτ ι hτι).1 :=
  IsOpenImmersion.lift_fac _ _ _

theorem restrictedMul_compatibility :
    NeronModelInfra.schemeHomOverComp (wW f L p D τ hτ ι hτι) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      L.mul _ (γW f L p D τ hτ ι hτι)
        (NeronModelInfra.schemeHomOverComp (vW f L p D τ hτ ι hτι) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) := by
  have e : NeronModelInfra.schemeHomOverComp (vW f L p D τ hτ ι hτι) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      vGW f L p D τ hτ ι hτι :=
    Subtype.ext (by simp [vW, vGW, v₀, vG₀])
  rw [e]
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, restrictedMul_comp_inclusion₂]
  change _ = (L.mul _ (schemeHomOverComp _ rfl (γ₀ f p D ι)) (schemeHomOverComp _ rfl (vG₀ f p D τ hτ ι hτι))).1
  rw [← L.mul_natural]
  rfl

variable (hc : a.Compatible L V (ι ≫ D.ι) (by rw [Category.assoc, ← hτ, ← Category.assoc, hτι]))

include hc in
theorem definedW : a.Defined (γW f L p D τ hτ ι hτι) (modelPoint (ι ≫ D.ι) (j_comp f p D τ hτ ι hτι) (vW f L p D τ hτ ι hτι)) :=
  (hc _ _ _ _ (restrictedMul_compatibility f L p D τ hτ ι hτι)).choose

include hc in
theorem actW : a.act _ _ (definedW f L p D τ hτ ι hτι a hc) =
    modelPoint (ι ≫ D.ι) (j_comp f p D τ hτ ι hτι) (wW f L p D τ hτ ι hτι) :=
  (hc _ _ _ _ (restrictedMul_compatibility f L p D τ hτ ι hτι)).choose_spec

def θd : ((W f L p D τ hτ ι hτι : (GV f p D ι).Opens) : Scheme.{u}) ⟶ (a.dom : Scheme.{u}) :=
  a.liftDom _ _ (definedW f L p D τ hτ ι hτι a hc)

theorem θd_ι : θd f L p D τ hτ ι hτι a hc ≫ a.dom.ι = (W f L p D τ hτ ι hτι).ι ≫ pullback.fst _ _ := by
  rw [θd, liftDom_ι]
  apply pullback.hom_ext
  · erw [pullback.lift_fst]
    simp only [γW, γ₀, schemeHomOverComp_coe, Category.assoc]
  · erw [pullback.lift_snd]
    simp only [modelPoint_coe, vW, v₀, schemeHomOverComp_coe, Category.assoc]
    rw [pullback.condition]

theorem θd_hom : θd f L p D τ hτ ι hτι a hc ≫ a.hom = (wW f L p D τ hτ ι hτι).1 ≫ ι ≫ D.ι := by
  have := congrArg Subtype.val (actW f L p D τ hτ ι hτι a hc)
  simp [act_coe, modelPoint] at this
  exact this

scoped instance : IsOpenImmersion (θd f L p D τ hτ ι hτι a hc) := by
  have : IsOpenImmersion (θd f L p D τ hτ ι hτι a hc ≫ a.dom.ι) := by
    rw [θd_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ a.dom.ι

abbrev U : (a.dom : Scheme.{u}).Opens := a.hom ⁻¹ᵁ D

theorem range_θd : Set.range (θd f L p D τ hτ ι hτι a hc) ⊆ Set.range (U f p D a).ι := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  show a.hom (θd f L p D τ hτ ι hτι a hc w) ∈ (D : Set P)
  rw [← Scheme.Hom.comp_apply, θd_hom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (ι _).2

def θU : ((W f L p D τ hτ ι hτι : (GV f p D ι).Opens) : Scheme.{u}) ⟶ ((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u}) :=
  IsOpenImmersion.lift (U f p D a).ι _ (range_θd f L p D τ hτ ι hτι a hc)

theorem θU_ι : θU f L p D τ hτ ι hτι a hc ≫ (U f p D a).ι = θd f L p D τ hτ ι hτι a hc :=
  IsOpenImmersion.lift_fac _ _ _

scoped instance : IsOpenImmersion (θU f L p D τ hτ ι hτι a hc) := by
  have : IsOpenImmersion (θU f L p D τ hτ ι hτι a hc ≫ (U f p D a).ι) := by
    rw [θU_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ (U f p D a).ι

abbrev tU : ((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of k) :=
  ((U f p D a).ι ≫ a.dom.ι ≫ pullback.fst f p) ≫ f

def γU : SchemeHomOver (tU f p D a) f := ⟨(U f p D a).ι ≫ a.dom.ι ≫ pullback.fst f p, rfl⟩

theorem range_Uι_hom : Set.range ((U f p D a).ι ≫ a.hom) ⊆ Set.range D.ι := by
  rintro _ ⟨u, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact u.2

def hU : ((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u}) ⟶ (D : Scheme.{u}) :=
  IsOpenImmersion.lift D.ι _ (range_Uι_hom f p D a)

theorem restrictedActionHom_comp_inclusion : hU f p D a ≫ D.ι = (U f p D a).ι ≫ a.hom := IsOpenImmersion.lift_fac _ _ _

include hτ in
theorem restrictedActionHom_comp_over : (hU f p D a ≫ τ) ≫ f = tU f p D a := by
  calc (hU f p D a ≫ τ) ≫ f = hU f p D a ≫ (τ ≫ f) := Category.assoc _ _ _
    _ = hU f p D a ≫ (D.ι ≫ p) := by rw [hτ]
    _ = (hU f p D a ≫ D.ι) ≫ p := (Category.assoc _ _ _).symm
    _ = ((U f p D a).ι ≫ a.hom) ≫ p := by rw [restrictedActionHom_comp_inclusion]
    _ = (U f p D a).ι ≫ (a.hom ≫ p) := Category.assoc _ _ _
    _ = (U f p D a).ι ≫ (a.dom.ι ≫ pullback.snd f p ≫ p) := by rw [a.hom_comp]
    _ = (U f p D a).ι ≫ (a.dom.ι ≫ (pullback.fst f p ≫ f)) := by rw [← pullback.condition]
    _ = tU f p D a := by simp only [tU, Category.assoc]

def gU : SchemeHomOver (tU f p D a) f := ⟨hU f p D a ≫ τ, restrictedActionHom_comp_over f p D τ hτ a⟩

def βU : SchemeHomOver (tU f p D a) f := L.mul _ (L.inv _ (γU f p D a)) (gU f p D τ hτ a)

def ψ : ((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u}) ⟶ pullback p f :=
  pullback.lift ((U f p D a).ι ≫ a.dom.ι ≫ pullback.snd f p) (βU f L p D τ hτ a).1 (by
    rw [(βU f L p D τ hτ a).2, Category.assoc, Category.assoc, ← pullback.condition]
    simp only [tU, Category.assoc])

def Γ : (D : Scheme.{u}) ⟶ pullback p f := pullback.lift D.ι τ hτ.symm

theorem isClosed_range_Γ [IsSeparated p] [IsProper τ] : IsClosed (Set.range (Γ f p D τ hτ)) := by
  haveI : IsProper (Γ f p D τ hτ ≫ pullback.snd p f) := by
    rw [Γ]; erw [pullback.lift_snd]; infer_instance
  haveI : IsProper (Γ f p D τ hτ) := IsProper.of_comp (Γ f p D τ hτ) (pullback.snd p f)
  exact (Γ f p D τ hτ).isClosedMap.isClosed_range

include hτι in
theorem openLift_comp_openMap : θU f L p D τ hτ ι hτι a hc ≫ hU f p D a = (wW f L p D τ hτ ι hτι).1 ≫ ι := by
  rw [← cancel_mono D.ι, Category.assoc, restrictedActionHom_comp_inclusion, ← Category.assoc, θU_ι, θd_hom, Category.assoc]

include hτι in
theorem θU_βU : θU f L p D τ hτ ι hτι a hc ≫ (βU f L p D τ hτ a).1 =
    (vW f L p D τ hτ ι hτι).1 ≫ V.ι := by

  have et : θU f L p D τ hτ ι hτι a hc ≫ tU f p D a = tW f L p D τ hτ ι hτι := by
    simp only [tU, tW, tGV, ← Category.assoc]
    rw [θU_ι, θd_ι]
  let X' : SchemeHomOver (θU f L p D τ hτ ι hτι a hc ≫ tU f p D a) f :=
    schemeHomOverComp _ rfl (γU f p D a)
  let Y' : SchemeHomOver (θU f L p D τ hτ ι hτι a hc ≫ tU f p D a) f :=
    schemeHomOverComp _ rfl (gU f p D τ hτ a)
  let Z' : SchemeHomOver (θU f L p D τ hτ ι hτι a hc ≫ tU f p D a) f :=
    ⟨(vW f L p D τ hτ ι hτι).1 ≫ V.ι, by rw [et]; exact (vGW f L p D τ hτ ι hτι).2⟩
  have hX : X'.1 = (γW f L p D τ hτ ι hτι).1 := by
    simp only [X', schemeHomOverComp_coe, γU, γW, γ₀, ← Category.assoc, θU_ι, θd_ι]
  have hY : Y'.1 = (L.mul _ X' Z').1 := by
    have h1 : Y'.1 = (L.mul _ (γW f L p D τ hτ ι hτι) (vGW f L p D τ hτ ι hτι)).1 := by
      simp only [Y', schemeHomOverComp_coe, gU]
      rw [← Category.assoc, openLift_comp_openMap, Category.assoc, hτι, restrictedMul_comp_inclusion₂]
      change _ = (L.mul _ (schemeHomOverComp _ rfl (γ₀ f p D ι)) (schemeHomOverComp _ rfl (vG₀ f p D τ hτ ι hτι))).1
      rw [← L.mul_natural]; rfl
    rw [h1]
    exact mul_val_congr L et.symm _ _ _ _ hX.symm rfl
  have key : schemeHomOverComp _ rfl (βU f L p D τ hτ a) = Z' := by
    rw [βU, L.mul_natural, inv_natural]
    change L.mul _ (L.inv _ X') Y' = Z'
    rw [Subtype.ext hY, inv_mul_cancel_left]
  exact congrArg Subtype.val key

include hτι in
theorem θU_ψ : θU f L p D τ hτ ι hτι a hc ≫ ψ f L p D τ hτ a =
    ((vW f L p D τ hτ ι hτι).1 ≫ ι) ≫ Γ f p D τ hτ := by
  apply pullback.hom_ext
  · rw [Category.assoc, ψ, Category.assoc, Γ]
    erw [pullback.lift_fst, pullback.lift_fst]
    rw [← Category.assoc, θU_ι, ← Category.assoc, θd_ι, Category.assoc, pullback.condition]
    simp only [vW, v₀, schemeHomOverComp_coe, Category.assoc]
  · rw [Category.assoc, ψ, Category.assoc, Γ]
    erw [pullback.lift_snd, pullback.lift_snd]
    rw [θU_βU, Category.assoc, hτι]

include hτ hτι in

def σX : (V : Scheme.{u}) ⟶ pullback f p :=
  pullback.lift (L.one (V.ι ≫ f)).1 (ι ≫ D.ι) (by rw [(L.one (V.ι ≫ f)).2, j_comp f p D τ hτ ι hτι])

def σ : (V : Scheme.{u}) ⟶ GV f p D ι :=
  pullback.lift (σX f L p D τ hτ ι hτι) (𝟙 _) (by
    rw [Category.id_comp]; exact pullback.lift_snd _ _ _)

theorem σ_m₀ : σ f L p D τ hτ ι hτι ≫ (m₀ f L p D τ hτ ι hτι).1 = V.ι := by
  have et : σ f L p D τ hτ ι hτι ≫ tGV f p D ι = V.ι ≫ f := by
    simp only [tGV, σ, σX, ← Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst]
    exact (L.one (V.ι ≫ f)).2
  have h1 : (schemeHomOverComp (σ f L p D τ hτ ι hτι) rfl (m₀ f L p D τ hτ ι hτι)).1 =
      (L.mul _ (L.one (V.ι ≫ f)) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)).1 := by
    rw [m₀, L.mul_natural]
    apply mul_val_congr L et
    · simp only [schemeHomOverComp_coe, γ₀, σ, σX]
      erw [pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [schemeHomOverComp_coe, vG₀, σ]
      erw [pullback.lift_snd_assoc, Category.id_comp]
  rw [L.one_mul] at h1
  exact h1

scoped instance [Nonempty (V : Scheme.{u})] : Nonempty ((W f L p D τ hτ ι hτι : (GV f p D ι).Opens) : Scheme.{u}) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
  refine ⟨⟨σ f L p D τ hτ ι hτι v, ?_⟩⟩
  show (m₀ f L p D τ hτ ι hτι).1 (σ f L p D τ hτ ι hτι v) ∈ (V : Set G)
  rw [← Scheme.Hom.comp_apply, σ_m₀]
  exact v.2

include L hτ hτι hc in
theorem snd_mem [IsAlgClosed k] [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P] [IsProper τ] [Nonempty (V : Scheme.{u})]
    (z : ↥(a.dom : Scheme.{u})) (hz : a.hom.base z ∈ (D : Set P)) :
    (pullback.snd f p).base (a.dom.ι.base z) ∈ (D : Set P) := by

  haveI : GeometricallyIrreducible f := geometricallyIrreducible L
  haveI : IrreducibleSpace ↥(pullback f p) := inferInstance
  haveI : Nonempty ((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u}) := ⟨⟨z, hz⟩⟩
  haveI : Nonempty (a.dom : Scheme.{u}) := ⟨z⟩
  haveI : IrreducibleSpace (a.dom : Scheme.{u}) := a.dom.ι.isOpenEmbedding.irreducibleSpace
  haveI : IrreducibleSpace ((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u}) :=
    (U f p D a).ι.isOpenEmbedding.irreducibleSpace

  let S : Set ↥((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u}) :=
    (ψ f L p D τ hτ a).base ⁻¹' Set.range (Γ f p D τ hτ)
  have hS : IsClosed S := (isClosed_range_Γ f p D τ hτ).preimage (ψ f L p D τ hτ a).continuous
  have hsub : Set.range (θU f L p D τ hτ ι hτι a hc) ⊆ S := by
    rintro _ ⟨w, rfl⟩
    show (ψ f L p D τ hτ a) (θU f L p D τ hτ ι hτι a hc w) ∈ Set.range (Γ f p D τ hτ)
    rw [← Scheme.Hom.comp_apply, θU_ψ, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  have hopen : IsOpen (Set.range (θU f L p D τ hτ ι hτι a hc)) :=
    (θU f L p D τ hτ ι hτι a hc).isOpenEmbedding.isOpen_range
  have hne : (Set.range (θU f L p D τ hτ ι hτι a hc)).Nonempty := Set.range_nonempty _
  have hdense : Dense (Set.range (θU f L p D τ hτ ι hτι a hc)) := hopen.dense hne
  have hSuniv : S = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_eq]
    exact hS.closure_subset_iff.mpr hsub
  have hzS : (⟨z, hz⟩ : ↥((U f p D a : (a.dom : Scheme.{u}).Opens) : Scheme.{u})) ∈ S := by
    rw [hSuniv]; trivial
  obtain ⟨d, hd⟩ := hzS
  have h1 := congrArg (pullback.fst p f).base hd
  change ((Γ f p D τ hτ) ≫ pullback.fst p f) d = ((ψ f L p D τ hτ a) ≫ pullback.fst p f) ⟨z, hz⟩ at h1
  rw [Γ, ψ] at h1
  erw [pullback.lift_fst, pullback.lift_fst] at h1
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
  have hz' : (U f p D a).ι ⟨z, hz⟩ = z := rfl
  rw [hz'] at h1
  rw [← h1, Scheme.Opens.ι_apply]
  exact d.2

end Main

end BdryStable
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian.PartialAction.BdryStable"
end PartialAction
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian.PartialAction.BdryStable FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian.PartialAction"
end GoodReductionJacobian
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian.PartialAction.BdryStable FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian.PartialAction.BdryStable FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.GoodReductionJacobian"

open GoodReductionJacobian.PartialAction.BdryStable in

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
    (a : PartialAction k f p)
    (hc : a.Compatible L V (ι ≫ D.ι) (by rw [Category.assoc, ← hτ, ← Category.assoc, hτι]))
    (z : ↥(a.dom : Scheme.{u})) (hz : (pullback.snd f p).base (a.dom.ι.base z) ∉ (D : Set P)) :
    a.hom.base z ∉ (D : Set P) :=
  fun hmem => hz (snd_mem f L p D τ hτ ι hτι a hc z hmem)
end S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.hom_base_notMem_of_snd_notMem_of_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
    (a : PartialAction k f p)
    (hc : a.Compatible L V (ι ≫ D.ι) (by rw [Category.assoc, ← hτ, ← Category.assoc, hτι]))
    (z : ↥(a.dom : Scheme.{u})) (hz : (pullback.snd f p).base (a.dom.ι.base z) ∉ (D : Set P)) :
    a.hom.base z ∉ (D : Set P) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_hom_base_notMem_of_snd_notMem_of_isProper.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_topologicalKrullDim_eq_of_iso_opens

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY] [IsIntegral X] [IsIntegral Y]
    (U : X.Opens) (U' : Y.Opens) (hU : (U : Set X).Nonempty) (e : (U : Scheme.{u}) ≅ (U' : Scheme.{u})) :
    topologicalKrullDim ↥X = topologicalKrullDim ↥Y := by

  obtain ⟨x, hx⟩ := hU
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    (U : Scheme.{u}).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (⟨x, hx⟩ : ↥U))
      isOpen_univ

  have hVX : IsAffineOpen (U.ι ''ᵁ V) := hV.image_of_isOpenImmersion U.ι
  have hVU' : IsAffineOpen (e.hom ''ᵁ V) := hV.image_of_isOpenImmersion e.hom
  have hVY : IsAffineOpen (U'.ι ''ᵁ (e.hom ''ᵁ V)) := hVU'.image_of_isOpenImmersion U'.ι
  have hneX : ((U.ι ''ᵁ V : X.Opens) : Set X).Nonempty := ⟨_, ⟨_, hxV, rfl⟩⟩
  have hneY : ((U'.ι ''ᵁ (e.hom ''ᵁ V) : Y.Opens) : Set Y).Nonempty :=
    ⟨_, ⟨e.hom ⟨x, hx⟩, ⟨_, hxV, rfl⟩, rfl⟩⟩

  let ε : Γ(X, U.ι ''ᵁ V) ≅ Γ(Y, U'.ι ''ᵁ (e.hom ''ᵁ V)) :=
    U.ι.appIso V ≪≫ (e.hom.appIso V).symm ≪≫ (U'.ι.appIso _).symm
  rw [AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral fX hVX hneX,
    AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral fY hVY hneY]
  exact ringKrullDim_eq_of_ringEquiv ε.commRingCatIsoToRingEquiv
end S_AlgebraicGeometry_topologicalKrullDim_eq_of_iso_opens
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.topologicalKrullDim_eq_of_iso_opens
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY] [IsIntegral X] [IsIntegral Y]
    (U : X.Opens) (U' : Y.Opens) (hU : (U : Set X).Nonempty) (e : (U : Scheme.{u}) ≅ (U' : Scheme.{u})) :
    topologicalKrullDim ↥X = topologicalKrullDim ↥Y := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_topologicalKrullDim_eq_of_iso_opens.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace

universe u

namespace ClosureImageCodimOne

theorem isIntegrallyClosed_stalk_of_isIso_stalkMap
    {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X) [IsIso (g.stalkMap x)]
    (h : IsIntegrallyClosed (Y.presheaf.stalk (g.base x))) : IsIntegrallyClosed (X.presheaf.stalk x) := by
  haveI := h
  exact IsIntegrallyClosed.of_equiv (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv

theorem isProper_of_comp_eq {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [IsProper fX] [IsSeparated fY] (g : X ⟶ Y) (hg : g ≫ fY = fX) : IsProper g := by
  haveI : IsProper (g ≫ fY) := by rw [hg]; infer_instance
  exact IsProper.of_comp g fY

theorem eq_genericPoint_of_ringKrullDim_stalk_eq_zero
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsIntegral X]
    (x : X) (hx : ringKrullDim (X.presheaf.stalk x) = 0) : x = genericPoint X := by

  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  letI := X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  haveI := hU.isLocalization_stalk ⟨x, hxU⟩
  have hh : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.height = 0 := by
    have := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      (X.presheaf.stalk x)
    rw [hx] at this
    exact_mod_cast this.symm
  have hmin : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal = ⊥ := by
    have h0 := Ideal.height_eq_zero_iff.mp hh
    rw [IsDomain.minimalPrimes_eq_singleton_bot] at h0
    exact h0
  have hgen : hU.primeIdealOf ⟨x, hxU⟩ = genericPoint (Spec Γ(X, U)) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext hmin
  calc x = hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) := (hU.fromSpec_primeIdealOf ⟨x, hxU⟩).symm
    _ = hU.fromSpec (genericPoint (Spec Γ(X, U))) := by rw [hgen]
    _ = genericPoint X := genericPoint_eq_of_isOpenImmersion hU.fromSpec

theorem isIntegral_pullback_of_geometricallyIrreducible_of_smooth
    {k : Type u} [Field k] {G P : Scheme.{u}} (f : G ⟶ Spec (.of k)) (p : P ⟶ Spec (.of k))
    [GeometricallyIrreducible f] [Smooth f] [LocallyOfFiniteType p] [IsIntegral P] :
    IsIntegral (pullback f p) := by
  haveI : IrreducibleSpace ↥(pullback f p) := inferInstance
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsReduced (pullback f p) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.snd f p)
  haveI : Nonempty ↥(pullback f p) := inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end ClosureImageCodimOne

namespace ClosureImageCodimOne

theorem isIntegrallyClosed_sections_of_stalk {X : Scheme.{u}} [IsIntegral X] {W : X.Opens}
    (hW : IsAffineOpen W) [Nonempty W] (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(X, W) := by
  refine IsIntegrallyClosed.of_localization_maximal (fun p _ hp => ?_)
  haveI : p.IsPrime := hp.isPrime
  have hmem : hW.fromSpec ⟨p, hp.isPrime⟩ ∈ W := by
    have h : (hW.fromSpec ⟨p, hp.isPrime⟩ : X) ∈ Set.range hW.fromSpec := ⟨_, rfl⟩
    rwa [hW.range_fromSpec] at h
  let x : W := ⟨hW.fromSpec ⟨p, hp.isPrime⟩, hmem⟩
  letI := X.presheaf.algebra_section_stalk x
  have hx : hW.primeIdealOf x = ⟨p, hp.isPrime⟩ := by
    apply hW.fromSpec.injective
    rw [hW.fromSpec_primeIdealOf]
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p := by
    have := hW.isLocalization_stalk x
    rw [hx] at this
    exact this
  haveI := hn (x : X)
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk (x : X))
      (Localization.AtPrime p)).toRingEquiv

theorem isIntegrallyClosed_stalk_pullback_of_smooth
    {k : Type u} [Field k] {G P : Scheme.{u}} (f : G ⟶ Spec (.of k)) (p : P ⟶ Spec (.of k))
    [Smooth f] [IsIntegral P] (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (ζ : ↥(pullback f p)) : IsIntegrallyClosed ((pullback f p).presheaf.stalk ζ) := by

  obtain ⟨_, ⟨S, hS, rfl⟩, hyS, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (pullback.snd f p ζ)) isOpen_univ
  haveI : Nonempty S := ⟨⟨_, hyS⟩⟩
  haveI : IsAffine (S : Scheme.{u}) := hS
  haveI : IsIntegrallyClosed Γ(P, S) := isIntegrallyClosed_sections_of_stalk hS hn
  haveI : IsIntegrallyClosed Γ((S : Scheme.{u}), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.Opens.topIso S).symm.commRingCatIsoToRingEquiv

  set V : (pullback f p).Opens := pullback.snd f p ⁻¹ᵁ S with hV
  have hζV : ζ ∈ V := hyS
  obtain ⟨-, hic⟩ := AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk
    (pullback.snd f p ∣_ S) (⟨ζ, hζV⟩ : ↥V)
  haveI := hic
  exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap ⟨ζ, hζV⟩)).symm.commRingCatIsoToRingEquiv

theorem geometricallyIrreducible_of_connectedSpace_of_smooth'
    {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k))
    [QuasiCompact f] [ConnectedSpace G] [Smooth f] (L : GoodReductionJacobian.RelativeGroupLaw k f) :
    GeometricallyIrreducible f := by
  obtain ⟨G₀, i, L₀, hi, -, hirr, hrange, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      k L
  have hsurj : Function.Surjective i.base := by
    rw [← Set.range_eq_univ]
    show Set.range i = Set.univ
    rw [hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have h : IsIrreducible (Set.univ : Set G) := by
    have := (IrreducibleSpace.isIrreducible_univ G₀).image i.base i.base.hom.continuous.continuousOn
    rwa [Set.image_univ, Set.range_eq_univ.mpr hsurj] at this
  haveI : IrreducibleSpace G := (irreducibleSpace_def G).2 h
  exact AlgebraicGeometry.GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed f

theorem isIntegral_of_geometricallyIrreducible_of_smooth
    {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GeometricallyIrreducible f] [Smooth f] :
    IsIntegral G := by
  haveI : IrreducibleSpace G := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  haveI : IsReduced G := AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem isIso_stalkMap_of_isIso_morphismRestrict {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens) [IsIso (g ∣_ U)]
    (x : X) (hx : g.base x ∈ U) : IsIso (g.stalkMap x) := by
  have e := morphismRestrictStalkMap g U ⟨x, hx⟩
  haveI h0 : IsIso ((g ∣_ U).stalkMap ⟨x, hx⟩) := inferInstance
  have h : g.stalkMap x = e.inv.left ≫ (g ∣_ U).stalkMap ⟨x, hx⟩ ≫ e.hom.right := Arrow.iso_w' e
  haveI h1 : IsIso e.inv.left := Arrow.isIso_left (sq := e.inv)
  haveI h2 : IsIso e.hom.right := Arrow.isIso_right (sq := e.hom)
  rw [h]; exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h0 h2)

theorem denseRange_hom_of_compatible
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f] (L : GoodReductionJacobian.RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι₀ : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι₀] (hι₀ : ι₀ ≫ p = V.ι ≫ f)
    (a : GoodReductionJacobian.PartialAction k f p) (hc : a.Compatible L V ι₀ hι₀) : DenseRange a.hom.base := by

  let t : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := V.ι ≫ f
  let v : NeronModelInfra.SchemeHomOver t (V.ι ≫ f) := ⟨𝟙 _, Category.id_comp _⟩
  have hmul : NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : NeronModelInfra.SchemeHomOver (V.ι ≫ f) f) =
      L.mul t (L.one t) (NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : NeronModelInfra.SchemeHomOver (V.ι ≫ f) f)) :=
    (L.one_mul t _).symm
  obtain ⟨hd, hact⟩ := hc t (L.one t) v v hmul
  have hfac : a.liftDom (L.one t) (GoodReductionJacobian.PartialAction.modelPoint ι₀ hι₀ v) hd ≫ a.hom = ι₀ := by
    have := congrArg Subtype.val hact
    simpa [GoodReductionJacobian.PartialAction.act, GoodReductionJacobian.PartialAction.modelPoint, v] using this
  have hsub : Set.range ι₀.base ⊆ Set.range a.hom.base := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(a.liftDom (L.one t) (GoodReductionJacobian.PartialAction.modelPoint ι₀ hι₀ v) hd).base y, by
      rw [← Scheme.Hom.comp_apply, hfac]⟩
  have hdense : Dense (Set.range ι₀.base) :=
    ι₀.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  exact hdense.mono hsub

end ClosureImageCodimOne

open ClosureImageCodimOne in
theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
    (w : P) (hw : w ∉ (D : Set P)) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : G.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ P') (hι' : ι' ≫ π ≫ p = V'.ι ≫ f) (a' : PartialAction k f (π ≫ p))
      (w' w'' : P'),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      topologicalKrullDim ↥P' = topologicalKrullDim ↥G ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧
      a'.Compatible L V' ι' hι' ∧ a'.Maximal ∧
      (∀ z : ↥(pullback f (π ≫ p)),
        ringKrullDim ((pullback f (π ≫ p)).presheaf.stalk z) ≤ 1 → z ∈ a'.dom) ∧
      π.base w' = w ∧
      ringKrullDim (P'.presheaf.stalk w') = 1 ∧ ringKrullDim (P'.presheaf.stalk w'') = 1 ∧
      closure (a'.hom.base '' ((a'.dom.ι ≫ pullback.snd f (π ≫ p)).base ⁻¹' closure {w'})) =
        closure {w''} := by

  have hι₀ : (ι ≫ D.ι) ≫ p = V.ι ≫ f := by rw [Category.assoc, ← hτ, ← Category.assoc, hτι]
  haveI : IsOpenImmersion (ι ≫ D.ι) := inferInstance
  obtain ⟨a, hc, hm, hcod⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_partialAction_compatible_maximal_of_isProper k f L p hn V (ι ≫ D.ι) hι₀

  haveI : GeometricallyIrreducible f := geometricallyIrreducible_of_connectedSpace_of_smooth' f L
  haveI : LocallyOfFiniteType f := inferInstance
  obtain ⟨ζ, hζcl, hζw, hζdim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w
  have hζ₁ : ringKrullDim ((pullback f p).presheaf.stalk ζ) = 1 := by rw [hζdim, hw₁]
  have hζdom : ζ ∈ a.dom := hcod ζ (by rw [hζ₁])
  have hζn : IsIntegrallyClosed ((pullback f p).presheaf.stalk ζ) := isIntegrallyClosed_stalk_pullback_of_smooth f p hn ζ

  haveI : IsIntegral (pullback f p) := isIntegral_pullback_of_geometricallyIrreducible_of_smooth f p
  haveI : Nonempty ↥(a.dom : Scheme.{u}) := ⟨⟨ζ, hζdom⟩⟩
  haveI : IsIntegral (a.dom : Scheme.{u}) := inferInstance
  haveI : LocallyOfFiniteType p := inferInstance
  have hdomα : DenseRange a.hom.base := denseRange_hom_of_compatible k f L p V (ι ≫ D.ι) hι₀ a hc
  have hbd : a.hom.base ⟨ζ, hζdom⟩ ∉ (D : Set P) :=
    GoodReductionJacobian.PartialAction.hom_base_notMem_of_snd_notMem_of_isProper k f L p D τ hτ V ι hτι a hc ⟨ζ, hζdom⟩ (by
      change (pullback.snd f p).base ζ ∉ (D : Set P); rw [hζw]; exact hw)
  have hnd : ringKrullDim (P.presheaf.stalk (a.hom.base ⟨ζ, hζdom⟩)) ≠ 0 := by
    intro h0
    apply hbd
    rw [eq_genericPoint_of_ringKrullDim_stalk_eq_zero p _ h0]

    obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
    exact ((genericPoint_spec P).mem_open_set_iff D.isOpen).mpr ⟨_, Set.mem_univ _, (ι.base v).2⟩

  obtain ⟨P'', p'', hP''i, hP''p, β, hβ, W, hWd, hβW, U', hU', hζU', α', hα', hα'ζ⟩ :=
    AlgebraicGeometry.exists_isProper_isIso_morphismRestrict_ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_eq_one
      (pullback.fst f p ≫ f) p a.dom a.hom (by rw [a.hom_comp, pullback.condition]) hdomα ζ hζdom hζ₁ hζn hnd

  haveI := hP''i; haveI := hP''p
  haveI : LocallyOfFiniteType p'' := inferInstance
  haveI : QuasiCompact p'' := inferInstance
  obtain ⟨P', ν, hP'i, hP'n, hνfin, hνsurj, hνdim, hνiso⟩ :=
    AlgebraicGeometry.exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k p''
  haveI := hP'i; haveI := hνfin
  refine ⟨P', ν ≫ β, ?_⟩

  haveI hβWn : IsIso (ν ∣_ (β ⁻¹ᵁ W)) := hνiso _ (fun y hy => by
    haveI := isIso_stalkMap_of_isIso_morphismRestrict β W y hy
    exact isIntegrallyClosed_stalk_of_isIso_stalkMap β y (hn _))
  haveI hπW : IsIso ((ν ≫ β) ∣_ W) := by
    rw [morphismRestrict_comp]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hβWn hβW

  let ι₀ : (V : Scheme.{u}) ⟶ P := ι ≫ D.ι
  let V' : G.Opens := V.ι ''ᵁ (ι₀ ⁻¹ᵁ W)
  let ι' : (V' : Scheme.{u}) ⟶ P' :=
    (V.ι.isoImage (ι₀ ⁻¹ᵁ W)).inv ≫ (ι₀ ∣_ W) ≫ inv ((ν ≫ β) ∣_ W) ≫ ((ν ≫ β) ⁻¹ᵁ W).ι
  have hι'π : ι' ≫ (ν ≫ β) = (V.ι.isoImage (ι₀ ⁻¹ᵁ W)).inv ≫ (ι₀ ⁻¹ᵁ W).ι ≫ ι₀ := by
    simp only [ι', Category.assoc]
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  have hι' : ι' ≫ (ν ≫ β) ≫ p = V'.ι ≫ f := by
    rw [← Category.assoc, hι'π, Category.assoc, Category.assoc, hι₀, ← Category.assoc ((ι₀ ⁻¹ᵁ W).ι),
      ← Category.assoc, Scheme.Hom.isoImage_inv_ι]
  haveI : IsOpenImmersion ι' := by
    simp only [ι']; infer_instance
  haveI : Nonempty (V' : Scheme.{u}) := by
    obtain ⟨x, ⟨v, rfl⟩, hxW⟩ := hWd.inter_open_nonempty _ ι₀.isOpenEmbedding.isOpen_range
      (Set.range_nonempty _)
    exact ⟨⟨V.ι.base v, (Scheme.Opens.mem_ι_image_iff V).mpr hxW⟩⟩

  haveI : IsProper β := isProper_of_comp_eq p'' p β hβ
  haveI : IsProper (ν ≫ β) := inferInstance
  haveI : IsProper ((ν ≫ β) ≫ p) := inferInstance
  obtain ⟨a', hc', hm', hcod'⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_partialAction_compatible_maximal_of_isProper k f L ((ν ≫ β) ≫ p)
      hP'n V' ι' hι'

  haveI : LocallyOfFiniteType p := inferInstance
  haveI : QuasiCompact p := inferInstance
  have hWne : (W : Set P).Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
    exact hWd.nonempty_iff.mpr ⟨ι₀.base v⟩
  obtain ⟨w', hπw', hisow'⟩ := AlgebraicGeometry.exists_base_eq_isIso_stalkMap_of_isProper_of_ringKrullDim_stalk_eq_one p (ν ≫ β) W
    hWne w hw₁ (hn w)
  have hw'₁ : ringKrullDim (P'.presheaf.stalk w') = 1 := by
    rw [← hw₁, ← hπw']
    exact (ringKrullDim_eq_of_ringEquiv (asIso ((ν ≫ β).stalkMap w')).commRingCatIsoToRingEquiv).symm
  haveI : LocallyOfFiniteType ((ν ≫ β) ≫ p) := inferInstance
  obtain ⟨ζ', hζ'cl, hζ'w, hζ'dim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f ((ν ≫ β) ≫ p) w'
  have hζ'dom : ζ' ∈ a'.dom := hcod' ζ' (by rw [hζ'dim, hw'₁])

  let w'' : P' := a'.hom.base ⟨ζ', hζ'dom⟩
  have hV'V : V' ≤ V := Scheme.Opens.ι_image_le _ _
  have hV'W : Set.range (G.homOfLE hV'V ≫ ι₀).base ⊆ (W : Set P) := by
    rintro _ ⟨x, rfl⟩
    change ι₀.base ((G.homOfLE hV'V).base x) ∈ (W : Set P)
    have hx : ((G.homOfLE hV'V).base x).1 ∈ (V' : Set G) := by
      rw [Scheme.homOfLE_apply]; exact x.2
    have : (G.homOfLE hV'V).base x ∈ ι₀ ⁻¹ᵁ W := (Scheme.Opens.mem_ι_image_iff V).mp hx
    exact this
  have hι'ι₀ : ι' ≫ ν ≫ β = G.homOfLE hV'V ≫ ι₀ := by
    rw [hι'π, ← Category.assoc]
    congr 1
    rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι]
    exact (Scheme.Hom.isoImage_inv_ι V.ι (ι₀ ⁻¹ᵁ W))
  haveI : IsSeparated p'' := inferInstance
  have hνw'' : ν.base w'' = α'.base ⟨ζ, hζU'⟩ :=
    GoodReductionJacobian.PartialAction.base_hom_eq_of_compatible_of_isIso_stalkMap k f L p V ι₀ hι₀ a hc w ζ hζdom
      hζcl p'' β hβ W U' hU' hζU' α' hα' ν V' hV'V hV'W ι' hι'ι₀ hι' a' hc' w' hπw' hisow' ζ' hζ'dom hζ'cl
  have hw''₁ : ringKrullDim (P'.presheaf.stalk w'') = 1 := by rw [hνdim, hνw'', hα'ζ]
  have hsweep : closure (a'.hom.base '' ((a'.dom.ι ≫ pullback.snd f ((ν ≫ β) ≫ p)).base ⁻¹' closure {w'})) =
      closure {w''} :=
    GoodReductionJacobian.PartialAction.closure_image_preimage_closure_eq_closure_singleton a' {w'} ζ' hζ'dom hζ'cl
  haveI : LocallyOfFiniteType ((ν ≫ β) ≫ p) := inferInstance
  have hdimP' : topologicalKrullDim ↥P' = topologicalKrullDim ↥G := by
    have h1 := AlgebraicGeometry.topologicalKrullDim_eq_of_iso_opens ((ν ≫ β) ≫ p) p ((ν ≫ β) ⁻¹ᵁ W) W
      (by obtain ⟨y, hy⟩ := hWne
          exact ⟨((inv ((ν ≫ β) ∣_ W)).base ⟨y, hy⟩).1, ((inv ((ν ≫ β) ∣_ W)).base ⟨y, hy⟩).2⟩)
      (asIso ((ν ≫ β) ∣_ W))
    haveI : IsIntegral G := isIntegral_of_geometricallyIrreducible_of_smooth f
    have h2 := AlgebraicGeometry.topologicalKrullDim_eq_of_iso_opens f p V ι₀.opensRange
      ((Scheme.Opens.nonempty_iff _).mp inferInstance) ι₀.isoOpensRange
    exact h1.trans h2.symm
  exact ⟨V', ι', hι', a', w', w'', hP'i, hP'n, inferInstance, hdimP', inferInstance, inferInstance, hc', hm', hcod',
    hπw', hw'₁, hw''₁, hsweep⟩
end S_GoodReductionJacobian_PartialAction_exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ G) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι)
    (w : P) (hw : w ∉ (D : Set P)) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : G.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ P') (hι' : ι' ≫ π ≫ p = V'.ι ≫ f) (a' : PartialAction k f (π ≫ p))
      (w' w'' : P'),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      topologicalKrullDim ↥P' = topologicalKrullDim ↥G ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧
      a'.Compatible L V' ι' hι' ∧ a'.Maximal ∧
      (∀ z : ↥(pullback f (π ≫ p)),
        ringKrullDim ((pullback f (π ≫ p)).presheaf.stalk z) ≤ 1 → z ∈ a'.dom) ∧
      π.base w' = w ∧
      ringKrullDim (P'.presheaf.stalk w') = 1 ∧ ringKrullDim (P'.presheaf.stalk w'') = 1 ∧
      closure (a'.hom.base '' ((a'.dom.ι ≫ pullback.snd f (π ≫ p)).base ⁻¹' closure {w'})) =
        closure {w''} := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one.solution
end
