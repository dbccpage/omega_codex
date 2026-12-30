import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentFiniteIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.ValuationBoundOfInertia
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaOfValuationBound
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyPullback
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingBilinear
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingLevelChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingUnique
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.Polarisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslationIsoAlgClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingSkewSymmetric
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationStabilizerFiniteTorsion
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianVeryAmpleOfGeometricFibres
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.ProjectiveSectionsOfVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.GlobalSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.VanishingDescendsFieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianTorsionPointUniqueness
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEtaleKernelCardinality
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelStructure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.DiscreteFrobeniusConjugationWildInertia
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.UniqueValuationExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfFiniteExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianAbelianSchemeOfProperIdentityComponent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.JacobianExistenceHenselian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfAdicComplete
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.FiniteDomainIsLocal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.UnipotentOfQuasiUnipotentTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaRestrictionSurjective
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS

section
variable {R : Type} [CommRing R] {A : SmallScheme₄} {f : A ⟶ Sp R}
def AdditivePoints (L : RelativeGroupLaw R f) (_ : L.IsCommutative) {T : SmallScheme₄} (t : T ⟶ Sp R) : Type := SchemeHomOver t f
variable (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
instance {T : SmallScheme₄} (t : T ⟶ Sp R) : AddCommGroup (AdditivePoints L hc t) where
  add x y := L.mul t x y
  zero := L.one t
  neg x := L.inv t x
  add_assoc := L.mul_assoc t
  zero_add := L.one_mul t
  add_zero := L.mul_one t
  neg_add_cancel := L.inv_mul_cancel t
  add_comm := hc t
  nsmul n x := L.nsmul t n x
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨L.one t⟩ ⟨L.mul t⟩ ⟨L.inv t⟩ (fun n x => L.nsmul t n x)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
def AdditivePoints.res {T T' : SmallScheme₄} {t : T ⟶ Sp R} {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t') :
    AdditivePoints L hc t →+ AdditivePoints L hc t' :=
  AddMonoidHom.mk' (fun x => GoodReductionJacobian.schemeHomOverComp ψ h x)
    fun x y => L.mul_natural t t' ψ h x y
theorem mul_val {T : SmallScheme₄} {t t' : T ⟶ Sp R} {x y : SchemeHomOver t f} {x' y' : SchemeHomOver t' f}
    (hx : x.1 = x'.1) (hy : y.1 = y'.1) : (L.mul t x y).1 = (L.mul t' x' y').1 := by
  obtain rfl : t = t' := by rw [← x.2, hx, x'.2]
  rw [Subtype.ext hx, Subtype.ext hy]
theorem comp_mul {T T' : SmallScheme₄} {t : T ⟶ Sp R} (ψ : T' ⟶ T) (x y : SchemeHomOver t f) {t' : T' ⟶ Sp R}
    {x' y' : SchemeHomOver t' f} (hx : x'.1 = ψ ≫ x.1) (hy : y'.1 = ψ ≫ y.1) :
    ψ ≫ (L.mul t x y).1 = (L.mul t' x' y').1 :=
  (congrArg Subtype.val (L.mul_natural t _ ψ rfl x y)).trans (mul_val L hx.symm hy.symm)
def IsGroupLawEndo (a : A ⟶ A) : Prop := ∀ {T : SmallScheme₄} (t : T ⟶ Sp R) (x y x' y' : SchemeHomOver t f),
  x'.1 = x.1 ≫ a → y'.1 = y.1 ≫ a → (L.mul t x y).1 ≫ a = (L.mul t x' y').1
structure Ac {O : Type} [Ring O] (act : O → SchemeHomOver f f) : Prop where
  hm : ∀ b, IsGroupLawEndo L (act b).1
  one : (act 1).1 = 𝟙 A
  mul : ∀ b b', (act (b * b')).1 = (act b').1 ≫ (act b).1
  add : ∀ b b', act (b + b') = L.mul f (act b) (act b')
def IsAdditiveOnPoints {R' : Type} [CommRing R'] {A' : SmallScheme₄} {f' : A' ⟶ Sp R'} (L' : RelativeGroupLaw R' f') (q : A' ⟶ A) : Prop :=
  ∀ {T : SmallScheme₄} (t' : T ⟶ Sp R') (t : T ⟶ Sp R) (x' y' : SchemeHomOver t' f') (x y : SchemeHomOver t f),
    x.1 = x'.1 ≫ q → y.1 = y'.1 ≫ q → (L'.mul t' x' y').1 ≫ q = (L.mul t x y).1
variable {L} in
def IsAdditiveOnPoints.hom {R' : Type} [CommRing R'] {A' : SmallScheme₄} {f' : A' ⟶ Sp R'} {L' : RelativeGroupLaw R' f'}
    (hc' : L'.IsCommutative) {q : A' ⟶ A} (h : IsAdditiveOnPoints L L' q) {φ : Sp R' ⟶ Sp R} (w : q ≫ f = f' ≫ φ)
    {T : SmallScheme₄} (t' : T ⟶ Sp R') (t : T ⟶ Sp R) (ht : t' ≫ φ = t) : AdditivePoints L' hc' t' →+ AdditivePoints L hc t :=
  AddMonoidHom.mk' (fun x => ⟨x.1 ≫ q, by rw [Category.assoc, w, ← Category.assoc, x.2, ht]⟩)
    fun x y => Subtype.ext (h t' t x y _ _ rfl rfl)
theorem isAdditiveOnPoints_baseChange {R' : Type} [CommRing R'] (φ : Sp R' ⟶ Sp R) : IsAdditiveOnPoints L (L.baseChange φ) (pullback.fst f φ) :=
  fun t' _ x' y' _ _ hx hy => (congrArg Subtype.val (L.baseChangePointToBase_mul φ t' x' y')).trans
    (mul_val L hx.symm hy.symm)
theorem IsGroupLawEndo.one {a : A ⟶ A} (ha : a ≫ f = f) (h : IsGroupLawEndo L a) (hc : L.IsCommutative) {T : SmallScheme₄} (t : T ⟶ Sp R) :
    (L.one t).1 ≫ a = (L.one t).1 := by
  let u : AdditivePoints L hc t →+ AdditivePoints L hc t := AddMonoidHom.mk' (fun x => ⟨x.1 ≫ a, by rw [Category.assoc, ha, x.2]⟩)
    fun x y => Subtype.ext (h t x y _ _ rfl rfl)
  exact congrArg Subtype.val (map_zero u)
end
theorem isAdditiveOnPoints_of_isBaseChange {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {φ : R →+* R'} {X : AbS R g} {X' : AbS R' g}
    {q : X'.A ⟶ X.A} (h : IsBC φ X X' q) : IsAdditiveOnPoints X.L X'.L q :=
  fun t' _ x' y' _ _ hx hy => (h.add t' x' y').trans (mul_val X.L hx.symm hy.symm)
theorem isBaseChange_of_isAdditiveOnPoints {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {φ : R →+* R'} {X : AbS R g} {X' : AbS R' g}
    {q : X'.A ⟶ X.A} (p : IsPullback q X'.f X.f (spm φ)) (h : IsAdditiveOnPoints X.L X'.L q) : IsBC φ X X' q :=
  ⟨p, fun t' x y => h t' _ x y _ _ rfl rfl⟩

section
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {B : SmallScheme₄} {gB : B ⟶ Sp R} (hN : NeronModelPropertyBundle R K gB)
include hN
theorem neron {T T' : SmallScheme₄} (t : T ⟶ Sp R) [Smooth t] {t' : T' ⟶ Sp K} {j : T' ⟶ T}
    (p : IsPullback j t' t (spm (algebraMap R K))) :
    (∀ v : T' ⟶ B, v ≫ gB = t' ≫ spm (algebraMap R K) → ∃ w : SchemeHomOver t gB, j ≫ w.1 = v) ∧
    ∀ w w' : SchemeHomOver t gB, j ≫ w.1 = j ≫ w'.1 → w = w' := by
  have hb := hN.neronMapping T t inferInstance
  replace p : IsPullback j t' t (specGenericFibreInclusion R K) := p
  have e1 : p.isoPullback.inv ≫ j = pullback.fst t (specGenericFibreInclusion R K) := p.isoPullback_inv_fst
  have e2 : p.isoPullback.inv ≫ t' = pullback.snd t (specGenericFibreInclusion R K) := p.isoPullback_inv_snd
  constructor
  · intro v hv
    obtain ⟨w, hw⟩ := hb.2 ⟨pullback.lift (p.isoPullback.inv ≫ v) (pullback.snd _ _) (by
      rw [Category.assoc, hv, ← Category.assoc, e2]; rfl), pullback.lift_snd _ _ _⟩
    refine ⟨w, ?_⟩
    have := genericFibreRestrict_coe_comp_fst gB t w (K := K)
    rw [hw, pullback.lift_fst, ← e1, Category.assoc] at this
    exact ((cancel_epi _).1 this).symm
  · intro w w' h
    apply hb.1
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst, ← e1, Category.assoc, h,
        Category.assoc]
    · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]

theorem neron_act {g : ℕ} (LB : RelativeGroupLaw R gB) (X : AbS K g) {q : X.A ⟶ B}
    (p : IsPullback q X.f gB (spm (algebraMap R K))) (ha : IsAdditiveOnPoints LB X.L q) {O : Type} [Ring O] (ι : O →+* End X) :
    ∃ act : O → SchemeHomOver gB gB, Ac LB act ∧ ∀ b, q ≫ (act b).1 = Hom.m (End.h (ι b)) ≫ q := by
  haveI := hN.smooth
  obtain ⟨hex, hun⟩ := neron hN gB p
  choose act hact using fun b => hex (Hom.m (End.h (ι b)) ≫ q) (by
    rw [Category.assoc, p.w, ← Category.assoc, Hom.over])
  refine ⟨act, ⟨fun b => ?_, ?_, fun b b' => ?_, fun b b' => ?_⟩, hact⟩
  · have key : ∀ {T : SmallScheme₄} (t' : T ⟶ Sp K) (t : T ⟶ Sp R) (x y x' y' : SchemeHomOver t gB),
        t = t' ≫ spm (algebraMap R K) → x'.1 = x.1 ≫ (act b).1 → y'.1 = y.1 ≫ (act b).1 →
        (LB.mul t x y).1 ≫ (act b).1 = (LB.mul t x' y').1 := by
      intro T t' t x y x' y' ht hx hy
      let a : X.Pt t' := ⟨p.lift x.1 t' (x.2.trans ht), p.lift_snd _ _ _⟩
      let c : X.Pt t' := ⟨p.lift y.1 t' (y.2.trans ht), p.lift_snd _ _ _⟩
      have h1 : x.1 = a.1 ≫ q := (p.lift_fst _ _ _).symm
      have h2 : y.1 = c.1 ≫ q := (p.lift_fst _ _ _).symm
      rw [← ha t' t a c x y h1 h2, Category.assoc, hact, ← Category.assoc,
        ← ha t' t (Hom.app (End.h (ι b)) t' a) (Hom.app (End.h (ι b)) t' c) x' y'
          (by rw [hx, h1, Category.assoc, hact, Hom.app_val, Category.assoc])
          (by rw [hy, h2, Category.assoc, hact, Hom.app_val, Category.assoc])]
      congr 1
      exact congrArg Subtype.val (map_add (Hom.app (End.h (ι b)) t') a c)
    let t₀ := pullback.fst gB gB ≫ gB
    let x₀ : SchemeHomOver t₀ gB := ⟨pullback.fst _ _, rfl⟩
    let y₀ : SchemeHomOver t₀ gB := ⟨pullback.snd _ _, pullback.condition.symm⟩
    have p₀ := IsPullback.of_hasPullback t₀ (spm (algebraMap R K))
    have h₀ := (neron hN t₀ p₀).2 (NeronModelInfra.schemeHomOverComp (LB.mul t₀ x₀ y₀) (act b))
      (LB.mul t₀ (NeronModelInfra.schemeHomOverComp x₀ (act b)) (NeronModelInfra.schemeHomOverComp y₀ (act b))) (by
        let r := fun z : SchemeHomOver t₀ gB => GoodReductionJacobian.schemeHomOverComp _ p₀.w z
        rw [NeronModelInfra.schemeHomOverComp_coe, ← Category.assoc, comp_mul LB _ x₀ y₀ (x' := r x₀) (y' := r y₀) rfl rfl,
          comp_mul LB _ _ _ (x' := r _) (y' := r _) rfl rfl]
        exact key _ _ _ _ _ _ rfl (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
    intro T t x y x' y' hx hy
    let ψ := pullback.lift x.1 y.1 (x.2.trans y.2.symm)
    have e1 : ψ ≫ pullback.fst _ _ = x.1 := pullback.lift_fst _ _ _
    have e2 : ψ ≫ pullback.snd _ _ = y.1 := pullback.lift_snd _ _ _
    rw [← comp_mul LB ψ x₀ y₀ e1.symm e2.symm, Category.assoc]
    refine (congrArg (fun z => ψ ≫ z.1) h₀).trans (comp_mul LB ψ _ _ ?_ ?_)
    · rw [hx, ← e1, Category.assoc]; rfl
    · rw [hy, ← e2, Category.assoc]; rfl
  · refine congrArg Subtype.val (hun (act 1) ⟨𝟙 _, Category.id_comp _⟩ ?_)
    rw [hact, map_one]; exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine congrArg Subtype.val (hun (act _) (NeronModelInfra.schemeHomOverComp (act b') (act b)) ?_)
    rw [hact, map_mul, NeronModelInfra.schemeHomOverComp_coe, reassoc_of% (hact b'), hact]
    exact Category.assoc _ _ _
  · refine hun _ _ ?_
    let r := fun z : SchemeHomOver gB gB => GoodReductionJacobian.schemeHomOverComp _ p.w z
    rw [hact, map_add, comp_mul LB q _ _ (x' := r _) (y' := r _) rfl rfl]
    exact ha X.f _ (End.h (ι b)).1 (End.h (ι b')).1 _ _ (hact b) (hact b')
end
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem geo_proper (hSP : SpecialProper) (dv : Div D) {κ : Type} [Field κ] [IsAlgClosed κ] {G : SmallScheme₄}
    (f : G ⟶ Sp κ) [IsSeparated f] [QuasiCompact f] [SmoothOfRelativeDimension D.g f] (L : RelativeGroupLaw κ f)
    (hc : L.IsCommutative) (act : D.O → SchemeHomOver f f) (ha : Ac L act)
    (ρ : T1 D dv.l dv.c →+ AdditivePoints L hc (𝟙 _)) (hl : (dv.l : κ) ≠ 0)
    (hcount : Nat.card {x : T1 D dv.l dv.c // (dv.c : D.O) • x = 0} ^ Module.finrank ℤ D.Z =
      (dv.l ^ padicValNat dv.l (Algebra.norm ℤ dv.c).natAbs) ^ (2 * D.g))
    (hρ : Function.Injective ρ) (hρa : ∀ (b : D.O) x, (ρ (b • x)).1 = (ρ x).1 ≫ (act b).1)
    (hdiv : ∀ m : ℕ, 0 < m → ∀ x : T1 D dv.l dv.c, ∃ y, m • y = x) :
    ∃ (G₀ : SmallScheme₄) (i : G₀ ⟶ G), IsOpenImmersion i ∧ IsClosedImmersion i ∧ IsProper (i ≫ f) ∧
      Set.range i = connectedComponent ((L.one (𝟙 _)).1 (closedPoint κ)) := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth D.g f
  obtain ⟨G₀, i, L₀, ho, hcl, hirr, hr, hm, hc₀, S, hS, hcov⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex κ L
  refine ⟨G₀, i, ho, hcl, ?_, hr⟩
  replace hc₀ : L₀.IsCommutative := hc₀ hc
  have had : IsAdditiveOnPoints L L₀ i := fun t' _ x' y' _ _ hx hy =>
    (congrArg Subtype.val (hm t' x' y')).trans (mul_val L hx.symm hy.symm)
  let θ := had.hom hc hc₀ (φ := 𝟙 _) (Category.comp_id _).symm (𝟙 _) (𝟙 _) (Category.comp_id _)
  have hθ : Function.Injective θ := fun x y h => Subtype.ext ((cancel_mono i).1 (congrArg Subtype.val h))
  have hfin : Finite (AdditivePoints L hc (𝟙 _) ⧸ θ.range) := by
    haveI := hS.to_subtype
    refine Finite.of_surjective (fun s : S => (QuotientAddGroup.mk (s.1 : AdditivePoints L hc (𝟙 _)) : _ ⧸ θ.range)) ?_
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨s, hs, a, rfl⟩ := hcov x
    refine ⟨⟨s, hs⟩, QuotientAddGroup.eq.2 ⟨a, ?_⟩⟩
    exact (neg_add_cancel_left (G := AdditivePoints L hc (𝟙 _)) s (θ a)).symm
  have hmem : ∀ x, ρ x ∈ θ.range := fun x => by
    obtain ⟨y, rfl⟩ := hdiv _ (Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite (H := θ.range))) x
    rw [map_nsmul]; exact AddSubgroup.nsmul_index_mem _ _
  choose ρ₀ hρ₀ using hmem
  have hsub : ∀ b, Set.range (i ≫ (act b).1) ⊆ Set.range i := fun b => by
    have h1 : (act b).1 ((L.one (𝟙 _)).1 (closedPoint κ)) = (L.one (𝟙 _)).1 (closedPoint κ) := by
      rw [← Scheme.Hom.comp_apply, IsGroupLawEndo.one L (act b).2 (ha.hm b) hc]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hr]
    refine (Continuous.image_connectedComponent_subset (act b).1.continuous _).trans ?_
    rw [h1]
  let a₀ : D.O → SchemeHomOver (i ≫ f) (i ≫ f) := fun b =>
    ⟨IsOpenImmersion.lift i (i ≫ (act b).1) (hsub b), by
      rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, (act b).2]⟩
  have e : ∀ b, (a₀ b).1 ≫ i = i ≫ (act b).1 := fun b => IsOpenImmersion.lift_fac _ _ _
  have e' : ∀ x, (ρ₀ x).1 ≫ i = (ρ x).1 := fun x => congrArg Subtype.val (hρ₀ x)
  haveI : SmoothOfRelativeDimension D.g (i ≫ f) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + D.g) (i ≫ f))
  let up : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ}, SchemeHomOver t (i ≫ f) → SchemeHomOver t f :=
    fun x => ⟨x.1 ≫ i, by rw [Category.assoc, x.2]⟩
  refine hSP k D dv κ G₀ (i ≫ f) L₀ a₀ ρ₀ hc₀ hl hcount (fun b T t x y => ?_) ?_ (fun b b' => ?_) (fun b b' => ?_)
    (fun x y h => hρ (by rw [← hρ₀, h, hρ₀])) (fun x y => hθ ?_) (fun b x => ?_)
  · rw [← cancel_mono i, Category.assoc, e, ← Category.assoc, had t t x y (up x) (up y) rfl rfl,
      had t t _ _ (up _) (up _) rfl rfl]
    refine ha.hm b t _ _ _ _ ?_ ?_ <;> simp [up, e]
  · rw [← cancel_mono i, e, ha.one]; simp
  · rw [← cancel_mono i, e, ha.mul, Category.assoc, e, reassoc_of% (e b')]
  · apply Subtype.ext
    rw [← cancel_mono i, e, ha.add, had _ _ _ _ (up _) (up _) rfl rfl]
    exact comp_mul L i _ _ (e b) (e b')
  · rw [hρ₀, map_add]
    refine Eq.trans ?_ (map_add θ (ρ₀ x) (ρ₀ y)).symm
    rw [hρ₀, hρ₀]
  · rw [← cancel_mono i, e', Category.assoc, e, ← Category.assoc, e', hρa]

theorem spec_proper (hSP : SpecialProper) (dv : Div D) {R : Type} [CommRing R] [IsLocalRing R] {κ : Type} [Field κ]
    [IsAlgClosed κ] (χ : ResidueField R →+* κ) (hχ : χ.IsIntegral) {B : SmallScheme₄}
    (f : B ⟶ Sp R) [IsSeparated f] [QuasiCompact f] [SmoothOfRelativeDimension D.g f] (L : RelativeGroupLaw R f)
    (hc : L.IsCommutative) (act : D.O → SchemeHomOver f f) (ha : Ac L act)
    (ρ : T1 D dv.l dv.c →+ AdditivePoints L hc (spm χ ≫ spm (residue R))) (hl : (dv.l : κ) ≠ 0)
    (hcount : Nat.card {x : T1 D dv.l dv.c // (dv.c : D.O) • x = 0} ^ Module.finrank ℤ D.Z =
      (dv.l ^ padicValNat dv.l (Algebra.norm ℤ dv.c).natAbs) ^ (2 * D.g))
    (hρ : Function.Injective ρ) (hρa : ∀ (b : D.O) x, (ρ (b • x)).1 = (ρ x).1 ≫ (act b).1)
    (hdiv : ∀ m : ℕ, 0 < m → ∀ x : T1 D dv.l dv.c, ∃ y, m • y = x)
    (G₁ : SmallScheme₄) (i₁ : G₁ ⟶ pullback f (spm (residue R))) [IsOpenImmersion i₁]
    (h₁ : Set.range i₁ = connectedComponent (((L.baseChange (spm (residue R))).one (𝟙 _)).1
      (closedPoint (ResidueField R)))) : IsProper (i₁ ≫ pullback.snd f (spm (residue R))) := by
  haveI : Smooth f := SmoothOfRelativeDimension.smooth D.g f
  let φ := spm χ ≫ spm (residue R)
  let q := pullback.fst f φ
  let f' := pullback.snd f φ
  let L' := L.baseChange φ
  have hc' : L'.IsCommutative := RelativeGroupLaw.IsCommutative.baseChange φ hc
  have had : IsAdditiveOnPoints L L' q := isAdditiveOnPoints_baseChange L φ
  have w : q ≫ f = f' ≫ φ := pullback.condition
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := D.g)
  haveI : SmoothOfRelativeDimension D.g f' := MorphismProperty.pullback_snd _ _ inferInstance
  have inj : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ} (x y : SchemeHomOver t f'), x.1 ≫ q = y.1 ≫ q → x = y :=
    fun x y h => Subtype.ext (pullback.hom_ext h (x.2.trans y.2.symm))
  let a' : D.O → SchemeHomOver f' f' := fun b =>
    ⟨pullback.lift (q ≫ (act b).1) f' (by rw [Category.assoc, (act b).2, w]), pullback.lift_snd _ _ _⟩
  have e : ∀ b, (a' b).1 ≫ q = q ≫ (act b).1 := fun b => pullback.lift_fst _ _ _
  let up : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ}, SchemeHomOver t f' → SchemeHomOver (t ≫ φ) f :=
    fun x => ⟨x.1 ≫ q, by rw [Category.assoc, w, ← Category.assoc, x.2]⟩
  have ha' : Ac L' a' := by
    refine ⟨fun b T t x y x' y' hx hy => ?_, ?_, fun b b' => ?_, fun b b' => inj _ _ ?_⟩
    · refine congrArg Subtype.val (inj (NeronModelInfra.schemeHomOverComp (L'.mul t x y) (a' b)) _ ?_)
      rw [NeronModelInfra.schemeHomOverComp_coe, Category.assoc, e, ← Category.assoc,
        had t _ x y (up x) (up y) rfl rfl, had t _ _ _ (up _) (up _) rfl rfl]
      refine ha.hm b _ _ _ _ _ ?_ ?_ <;> simp [up, e, hx, hy]
    · refine congrArg Subtype.val (inj (a' 1) ⟨𝟙 _, Category.id_comp _⟩ ?_)
      rw [e, ha.one]; simp
    · refine congrArg Subtype.val (inj (a' _) (NeronModelInfra.schemeHomOverComp (a' b') (a' b)) ?_)
      rw [e, ha.mul, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, e, reassoc_of% (e b')]
    · rw [e, ha.add, had _ _ _ _ (up _) (up _) rfl rfl]
      exact comp_mul L q _ _ (e b) (e b')
  let θ := had.hom hc hc' w (𝟙 _) φ (Category.id_comp _)
  have hθ : Function.Bijective θ := ⟨fun x y h => inj _ _ (congrArg Subtype.val h), fun y =>
    ⟨⟨pullback.lift y.1 (𝟙 _) (y.2.trans (Category.id_comp _).symm), pullback.lift_snd _ _ _⟩,
      Subtype.ext (pullback.lift_fst _ _ _)⟩⟩
  let θ' := AddEquiv.ofBijective θ hθ
  let ρ' := θ'.symm.toAddMonoidHom.comp ρ
  have e' : ∀ x, (ρ' x).1 ≫ q = (ρ x).1 := fun x => congrArg Subtype.val (θ'.apply_symm_apply (ρ x))
  obtain ⟨G₀, i, ho, hcl, hp, hr⟩ := geo_proper hSP dv f' L' hc' a' ha' ρ' hl hcount (θ'.symm.injective.comp hρ)
    (fun b x => congrArg Subtype.val (inj (ρ' _) (NeronModelInfra.schemeHomOverComp (ρ' x) (a' b)) (by
      rw [e', hρa, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, e, ← Category.assoc, e']))) hdiv
  let r : pullback f φ ⟶ pullback f (spm (residue R)) :=
    pullback.lift q (f' ≫ spm χ) (by rw [w, Category.assoc])
  have pr : IsPullback r f' (pullback.snd f (spm (residue R))) (spm χ) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f (spm (residue R)))
    rw [show r ≫ _ = q from pullback.lift_fst _ _ _]
    exact IsPullback.of_hasPullback f φ
  haveI : IsIntegralHom (spm χ) := IsIntegralHom.SpecMap_iff.2 hχ
  haveI : UniversallyClosed r := MorphismProperty.of_isPullback pr.flip inferInstance
  haveI : UniversallyOpen r := MorphismProperty.of_isPullback pr.flip inferInstance
  have h1 : (L'.one (𝟙 _)).1 ≫ r = spm χ ≫ ((L.baseChange (spm (residue R))).one (𝟙 _)).1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, show r ≫ _ = q from pullback.lift_fst _ _ _, Category.assoc]
      refine (congrArg Subtype.val (map_zero θ)).trans ?_
      rw [show ((L.baseChange (spm (residue R))).one (𝟙 _)).1 ≫ _ = _ from
        congrArg Subtype.val (L.baseChangePointToBase_one (spm (residue R)) (𝟙 _))]
      exact (congrArg Subtype.val (L.one_natural _ φ (spm χ) (by rw [Category.id_comp]))).symm
    · rw [Category.assoc, pr.w, ← Category.assoc, (L'.one (𝟙 _)).2, Category.assoc,
        ((L.baseChange (spm (residue R))).one (𝟙 _)).2]; simp
  have h2 : r ((L'.one (𝟙 _)).1 (closedPoint κ)) = ((L.baseChange (spm (residue R))).one (𝟙 _)).1
      (closedPoint (ResidueField R)) := by
    rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  have h3 : Set.range (i ≫ r) = Set.range i₁ := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, h₁, ← h2]
    apply Set.Subset.antisymm
    · rw [hr]; exact Continuous.image_connectedComponent_subset r.continuous _
    · refine IsClopen.connectedComponent_subset ⟨r.isClosedMap _ i.isClosedEmbedding.isClosed_range,
        r.isOpenMap _ i.isOpenEmbedding.isOpen_range⟩ ⟨_, ?_, rfl⟩
      rw [hr]; exact mem_connectedComponent
  let h := IsOpenImmersion.lift i₁ (i ≫ r) h3.le
  have hh : h ≫ i₁ = i ≫ r := IsOpenImmersion.lift_fac _ _ _
  haveI : Surjective h := ⟨fun y => by
    obtain ⟨x, hx⟩ := h3.ge ⟨y, rfl⟩
    exact ⟨x, i₁.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hh, hx])⟩⟩
  haveI : UniversallyClosed (h ≫ i₁ ≫ pullback.snd f (spm (residue R))) := by
    rw [reassoc_of% hh, pr.w, ← Category.assoc]; infer_instance
  haveI := UniversallyClosed.of_comp_surjective h (i₁ ≫ pullback.snd f (spm (residue R)))
  exact {}
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS
open scoped Pointwise
theorem specMap_comp₁₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem ptField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {X : SmallScheme₄} (f : X ⟶ Sp K)
    [LocallyOfFiniteType f] (x : Sp Ω ⟶ X) (hx : x ≫ f = spm (algebraMap K Ω)) :
    ∃ (L : IntermediateField K Ω) (z : Sp L ⟶ X), FiniteDimensional K L ∧ spm (algebraMap L Ω) ≫ z = x ∧
      z ≫ f = spm (algebraMap K L) ∧
      ∀ σ : Ω ≃ₐ[K] Ω, spm (σ : Ω →+* Ω) ≫ x = x → ∀ a ∈ L, σ a = a := by
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x (closedPoint Ω)) (U := ⊤) trivial
  have hr : Set.range x ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a (closedPoint Ω)]
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j x hr)
  have e : Spec.map φ ≫ j = x := by rw [hφ, IsOpenImmersion.lift_fac]
  obtain ⟨α, hα⟩ := Spec.map_surjective (j ≫ f)
  have hft : α.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map α) := by rw [hα]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have hc : φ.hom.comp α.hom = algebraMap K Ω := by
    have : Spec.map (α ≫ φ) = spm (algebraMap K Ω) := by rw [Spec.map_comp, hα, reassoc_of% e, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  letI : Algebra K R := α.hom.toAlgebra
  haveI : Algebra.FiniteType K R := hft
  let ψ : R →ₐ[K] Ω := ⟨φ.hom, fun a => RingHom.congr_fun hc a⟩
  let L : IntermediateField K Ω := Subalgebra.IsAlgebraic.toIntermediateField (S := ψ.range)
    fun a _ => Algebra.IsAlgebraic.isAlgebraic a
  let ψ' : R →ₐ[K] L := ψ.rangeRestrict
  haveI : Algebra.FiniteType K L := Algebra.FiniteType.of_surjective ψ' ψ.rangeRestrict_surjective
  refine ⟨L, Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ j, Algebra.IsIntegral.finite, ?_, ?_, ?_⟩
  · rw [← e, ← Category.assoc, ← Spec.map_comp]; rfl
  · rw [Category.assoc, ← hα, ← Spec.map_comp]
    congr 1
    ext a
    exact congrArg Subtype.val (ψ'.commutes a)
  · rintro σ hσ _ ⟨a, rfl⟩
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at hσ
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hσ)) a

variable {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
  (A : ValuationSubring Ω) (hA : ∀ x, x ∈ A ↔ IsIntegral R x)
include hA
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem mem_smul (σ : Ω ≃ₐ[K] Ω) (x : Ω) : σ x ∈ A ↔ x ∈ A := by
  rw [hA, hA]
  exact isIntegral_algEquiv (σ.restrictScalars R)
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem mem_inert (τ : Ω ≃ₐ[K] Ω) : τ ∈ A.inertiaSubgroupIn K ↔ ∀ a ∈ A, τ a - a ∈ A.nonunits := by
  refine ⟨fun h a ha => (A.valuation_sub_lt_one_of_mem_inertiaSubgroupIn h ha).2, fun h =>
    A.mem_inertiaSubgroupIn_of_valuation_sub_lt_one ?_ h⟩
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  exact mem_smul A hA τ⁻¹ x
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem conj_inert (σ τ : Ω ≃ₐ[K] Ω) (h : τ ∈ A.inertiaSubgroupIn K) : σ⁻¹ * τ * σ ∈ A.inertiaSubgroupIn K := by
  rw [mem_inert A hA] at h ⊢
  intro a ha
  have := h _ ((mem_smul A hA σ a).2 ha)
  rw [ValuationSubring.mem_nonunits_iff_or] at this ⊢
  have e : σ ((σ⁻¹ * τ * σ) a - a) = τ (σ a) - σ a := by simp
  rw [← e, map_eq_zero, ← map_inv₀, mem_smul A hA] at this
  exact this

def InertLift : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [Normal K M] (A : ValuationSubring L) (τ : M ≃ₐ[K] M),
    τ ∈ (A.comap (algebraMap M L)).inertiaSubgroupIn K →
    ∃ σ : L ≃ₐ[K] L, σ ∈ A.inertiaSubgroupIn K ∧ σ.restrictNormal M = τ

theorem etale_of_fix (hI : InertLift) [CharZero K] [Finite (ResidueField R)] [IsGalois K Ω] (F : IntermediateField K Ω)
    [FiniteDimensional K F] [IsGalois K F] (hF : ∀ τ ∈ A.inertiaSubgroupIn K, ∀ a ∈ F, τ a = a) :
    Algebra.Etale R (integralClosure R F) := by
  haveI : SMulCommClass (F ≃ₐ[K] F) R F := ⟨fun g r x => by
    rw [Algebra.smul_def, Algebra.smul_def, AlgEquiv.smul_def, AlgEquiv.smul_def, map_mul,
      IsScalarTower.algebraMap_apply R K F, AlgEquiv.commutes]⟩
  haveI : IsFractionRing (integralClosure R F) F := integralClosure.isFractionRing_of_finite_extension K F
  haveI : Module.Finite R (integralClosure R F) := IsIntegralClosure.finite R K F _
  haveI : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (by
    rw [IsScalarTower.algebraMap_eq R K F]; exact (algebraMap K F).injective.comp (IsFractionRing.injective R K))
  haveI : Module.Flat R (integralClosure R F) := inferInstance
  haveI := IsGaloisGroup.of_isFractionRing (F ≃ₐ[K] F) R (integralClosure R F) K F
  haveI : Algebra.FinitePresentation R (integralClosure R F) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : IsScalarTower R F Ω := .of_algebraMap_eq fun _ => rfl
  have hA' : ∀ x : F, x ∈ A.comap (algebraMap F Ω) ↔ IsIntegral R x := fun x => by
    rw [ValuationSubring.mem_comap, hA]
    exact isIntegral_algHom_iff (IsScalarTower.toAlgHom R F Ω) (algebraMap F Ω).injective
  haveI : Algebra.FormallyUnramified R (integralClosure R F) := by
    rw [Algebra.formallyUnramified_iff_forall]
    rintro ⟨Q, hQ⟩
    haveI : PerfectField (Q.under R).ResidueField := by
      by_cases h0 : Q.under R = ⊥
      · haveI : CharZero R := (algebraMap R K).charZero_iff (IsFractionRing.injective R K) |>.2 inferInstance
        haveI : CharZero (Q.under R).ResidueField := by
          refine (RingHom.charZero_iff (ϕ := algebraMap R _) ?_).1 inferInstance
          rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_algebraMap_residueField, h0]
        infer_instance
      · haveI : (Q.under R).IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 inferInstance
        haveI : Finite (R ⧸ Q.under R) := by
          rw [IsLocalRing.eq_maximalIdeal this]; exact inferInstanceAs (Finite (ResidueField R))
        haveI : Finite (Q.under R).ResidueField :=
          Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField (Q.under R)).2
        infer_instance
    rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under R) Q (F ≃ₐ[K] F),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := F ≃ₐ[K] F) (Q.under R) Q, Subgroup.card_eq_one, eq_bot_iff]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := hI K Ω F A τ ((mem_inert _ hA' τ).2 fun a ha => by
      have h1 : τ • (⟨a, (hA' a).1 ha⟩ : integralClosure R F) - ⟨a, (hA' a).1 ha⟩ ∈ Q := hτ _
      rw [ValuationSubring.mem_nonunits_iff_or]
      by_contra hn
      push Not at hn
      refine hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (IsUnit.of_mul_eq_one ⟨_, (hA' _).1 hn.2⟩ ?_))
      exact Subtype.ext (mul_inv_cancel₀ hn.1))
    rw [Subgroup.mem_bot]
    ext a
    exact (AlgEquiv.restrictNormal_commutes σ F a).trans (hF σ hσ _ a.2)
  exact Algebra.Etale.of_formallyUnramified_of_flat

theorem extend_pt (hI : InertLift) [CharZero K] [Finite (ResidueField R)] [IsGalois K Ω] {B X : SmallScheme₄} {gB : B ⟶ Sp R}
    (hN : NeronModelPropertyBundle R K gB) {f : X ⟶ Sp K} [LocallyOfFiniteType f] {q : X ⟶ B}
    (w : q ≫ gB = f ≫ spm (algebraMap R K)) (ψ : R →+* A) (hψ : A.subtype.comp ψ = algebraMap R Ω)
    (x : Sp Ω ⟶ X) (hx : x ≫ f = spm (algebraMap K Ω))
    (hfix : ∀ τ ∈ A.inertiaSubgroupIn K, spm (τ : Ω →+* Ω) ≫ x = x) :
    ∃ s : SchemeHomOver (spm ψ) gB, spm A.subtype ≫ s.1 = x ≫ q := by
  obtain ⟨L, z, hL, hz, hz', hσ⟩ := ptField f x hx
  let F := IntermediateField.normalClosure K L Ω
  have hF : ∀ τ ∈ A.inertiaSubgroupIn K, ∀ a ∈ F, τ a = a := by
    have : F ≤ IntermediateField.fixedField (A.inertiaSubgroupIn K) := by
      refine normalClosure_le_iff.2 fun g => ?_
      rintro _ ⟨a, rfl⟩ ⟨τ, hτ⟩
      let σ : Ω ≃ₐ[K] Ω := AlgEquiv.ofBijective (g.liftNormal Ω) (AlgHom.normal_bijective K Ω Ω _)
      have e : σ a = g a := g.liftNormal_commutes Ω a
      have := hσ _ (hfix _ (conj_inert A hA σ τ hτ)) a a.2
      show τ (g a) = g a
      rw [← e]
      simpa using congrArg σ this
    exact fun τ hτ a ha => this ha ⟨τ, hτ⟩
  haveI : IsGalois K F := {}
  have hle : L ≤ F := IntermediateField.le_normalClosure L
  haveI := etale_of_fix A hA hI F hF
  let S := integralClosure R F
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) F := IsIntegralClosure.isLocalization R K F S
  haveI : Algebra.IsPushout R S K F := Algebra.isPushout_of_isLocalization (nonZeroDivisors R) K S F
  have p : IsPullback (spm (algebraMap S F)) (spm (algebraMap K F)) (spm (algebraMap R S)) (spm (algebraMap R K)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R S K F)
  haveI : Smooth (spm (algebraMap R S)) := (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_algebraMap.2 inferInstance)
  obtain ⟨u, hu⟩ := (neron hN _ p).1 (spm (IntermediateField.inclusion hle).toRingHom ≫ z ≫ q) (by
    rw [Category.assoc, Category.assoc, w, reassoc_of% hz', ← Category.assoc, ← specMap_comp₁₂]; rfl)
  haveI : IsScalarTower R F Ω := .of_algebraMap_eq fun _ => rfl
  let χ : S →+* A := ((algebraMap F Ω).comp (algebraMap S F)).codRestrict A.toSubring fun s =>
    (hA _).2 (s.2.map (IsScalarTower.toAlgHom R F Ω))
  refine ⟨⟨spm χ ≫ u.1, ?_⟩, ?_⟩
  · rw [Category.assoc, u.2, ← specMap_comp₁₂]
    congr 1
    ext r
    exact (IsScalarTower.algebraMap_apply R F Ω r).symm.trans (RingHom.congr_fun hψ r).symm
  · show _ ≫ spm χ ≫ u.1 = _
    rw [← Category.assoc, ← specMap_comp₁₂, show A.subtype.comp χ = (algebraMap F Ω).comp (algebraMap S F) from rfl,
      specMap_comp₁₂, Category.assoc, hu, ← hz, ← Category.assoc, ← specMap_comp₁₂, Category.assoc]
    rfl
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian MonoidalCategory
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
open Cl
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g : ℕ} (X : AbS Ω g)

abbrev W (M : X.A.Modules) (n : ℕ) (P Q : X.L.AlgPoints X.comm Ω) (c : Ω) : Prop :=
  RiemannForm.IsLevelPairingValue X.f X.L M n (toPoint P) (toPoint Q) c

theorem W_unit (n : ℕ) (hn : (n : Ω) ≠ 0) (P Q : X.L.AlgPoints X.comm Ω) (hP : n • P = 0) (hQ : n • Q = 0) :
    W X (𝟙_ X.A.Modules) n P Q 1 := by
  refine (RiemannForm.forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso Ω X.f X.L X.comm
    X.bundle _ (inv_unit _) g X.dim n hn Q hQ).2 ?_ P hP
  refine (cl_eq (h := invertible_pullback _ (inv_unit _)) (h' := inv_unit _)).1 ?_
  rw [cl_pullback₂ _ (inv_unit _), cl_unit, map_zero]

theorem weilPairing_tensorPower (M : X.A.Modules) (hM : Inv M) (n : ℕ) (hn : (n : Ω) ≠ 0) (P Q : X.L.AlgPoints X.comm Ω)
    (hP : n • P = 0) (hQ : n • Q = 0) (d : Ω) (h : W X M n P Q d) : ∀ s, W X (tp M s) n P Q (d ^ s)
  | 0 => by rw [pow_zero]; exact W_unit X n hn P Q hP hQ
  | s + 1 => by
    rw [pow_succ]
    exact RiemannForm.isLevelPairingValue_mul_of_iso_tensor Ω X.f X.L X.comm X.bundle _ (invertible_tensorPower hM s) M hM
      (tp M (s + 1)) ⟨Iso.refl _⟩ n hn P Q hP hQ _ _ (weilPairing_tensorPower M hM n hn P Q hP hQ d h s) h

theorem W_nsmul (M : X.A.Modules) (hM : Inv M) (n : ℕ) (hn : (n : Ω) ≠ 0) (P Q : X.L.AlgPoints X.comm Ω)
    (hP : n • P = 0) (hQ : n • Q = 0) (d : Ω) (h : W X M n P Q d) : ∀ s, W X M n P ((s + 1) • Q) (d ^ (s + 1))
  | 0 => by rw [zero_add, one_nsmul, pow_one]; exact h
  | s + 1 => by
    have hsQ : n • ((s + 1) • Q) = 0 := by rw [smul_comm, hQ, smul_zero]
    rw [succ_nsmul _ (s + 1), pow_succ]
    exact (RiemannForm.isLevelPairingValue_add_left_and_add_right Ω X.f X.L X.comm X.bundle M hM n hn P P
      ((s + 1) • Q) Q hP hP hsQ hQ _ d d (W_nsmul M hM n hn P Q hP hQ d h s)).2 h

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian MonoidalCategory
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
open Cl

theorem pairDesc_holds : PairDesc := by
  intro Ω _ _ _ g X M r s x x' c hM hr hs hx hx' hW
  have hrs : ((r * s : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hr hs).ne'
  have hr' : (r : Ω) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have ht : ∀ (n : ℕ) (z : X.P Ω), n • z = 0 → n • (ofPoint z : X.L.AlgPoints X.comm Ω) = 0 :=
    fun n z hz => RelativeGroupLaw.AlgPoints.toPoint_injective (by
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul]; exact hz)
  have hP := ht _ x hx
  have hQ := ht _ x' hx'
  have EU := RiemannForm.existsUnique_isLevelPairingValue Ω X.f X.L X.comm X.bundle
  obtain ⟨d, hd, -⟩ := EU M hM (r * s) hrs _ _ hP hQ
  have hcs : c = d ^ s :=
    (EU (tp M s) (invertible_tensorPower hM s) (r * s) hrs _ _ hP hQ).unique hW (weilPairing_tensorPower X M hM _ hrs _ _ hP hQ d hd s)
  have hsP : r • (s • (ofPoint x : X.L.AlgPoints X.comm Ω)) = 0 := by rw [smul_smul, hP]
  have hsQ : r • (s • (ofPoint x' : X.L.AlgPoints X.comm Ω)) = 0 := by rw [smul_smul, hQ]
  obtain ⟨c', hc', -⟩ := EU M hM r hr' _ _ hsP hsQ
  have h1 := RiemannForm.isLevelPairingValue_mul_of_isLevelPairingValue_nsmul Ω X.f X.L X.comm X.bundle M hM
    r s hrs _ _ hP hsQ c' hc'
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h2 := W_nsmul X M hM (r * (s' + 1)) hrs _ _ hP hQ d hd s'
  have hsQ' : (r * (s' + 1)) • ((s' + 1) • (ofPoint x' : X.L.AlgPoints X.comm Ω)) = 0 := by
    rw [smul_comm, hQ, smul_zero]
  have hc'eq : c' = d ^ (s' + 1) := (EU M hM (r * (s' + 1)) hrs _ _ hP hsQ').unique h1 h2
  rw [hcs, ← hc'eq]
  have e1 : ((s' + 1) • x : X.P Ω) = toPoint ((s' + 1) • (ofPoint x : X.L.AlgPoints X.comm Ω)) :=
    (RelativeGroupLaw.AlgPoints.toPoint_nsmul _ _).symm
  have e2 : ((s' + 1) • x' : X.P Ω) = toPoint ((s' + 1) • (ofPoint x' : X.L.AlgPoints X.comm Ω)) :=
    (RelativeGroupLaw.AlgPoints.toPoint_nsmul _ _).symm
  rw [e1, e2]
  exact hc'

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NumberField
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem mem_polarisationKernel_iff_of_pairing_torsion {k : Type} [Field k] [NumberField k] (D : Dat k) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] (X : AbS Ω D.g) (M : X.A.Modules) (η : D.V →+ X.P Ω) (t : ℕ) (ζ : Multiplicative RatModInt →* Ωˣ)
    (ht : 0 < t) (hM : Inv M) (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ)
    (hsur : ∀ (x : X.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η y = x) (hζ : Function.Injective ζ)
    (hw : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X.f X.L M r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((t * r) • y) y')) : Ωˣ))
    (n : ℕ) (y : D.V) (hn : 0 < n) (hny : n • y ∈ D.Λ) : MemPolarisationKernel X M (η y) ↔ t • y ∈ D.Λ := by
  have htr : ∀ (n : ℕ) (z : X.P Ω), n • z = 0 → n • (ofPoint z : X.L.AlgPoints X.comm Ω) = 0 :=
    fun n z hz => RelativeGroupLaw.AlgPoints.toPoint_injective (by
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul]; exact hz)
  have hζ1 : ∀ a : RatModInt, (ζ (Multiplicative.ofAdd a) : Ω) = 1 → a = 0 := fun a h => by
    have h1 : ζ (Multiplicative.ofAdd a) = 1 := Units.ext h
    have h2 := hζ (h1.trans (map_one ζ).symm)
    exact Multiplicative.ofAdd.injective (h2.trans ofAdd_zero.symm)
  have hN : 0 < t * n := Nat.mul_pos ht hn
  have hN' : ((t * n : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hNy : (t * n) • y ∈ D.Λ := by rw [← smul_smul]; exact nsmul_mem hny t
  have hxN : (t * n) • (ofPoint (η y) : X.L.AlgPoints X.comm Ω) = 0 :=
    htr _ _ (by rw [← map_nsmul, (hker _).2 hNy])
  have key := RiemannForm.forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso Ω X.f X.L X.comm
    X.bundle M hM D.g X.dim (t * n) hN' _ hxN
  have mk := Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed Ω X.f X.L X.comm M hM
    (ofPoint (η y))
  refine mk.trans (key.symm.trans ⟨fun h => (D.perf (t • y)).2 fun z hz => ?_, fun hty P hP => ?_⟩)
  · have hy' : (t * n) • (((t * n : ℕ) : ℚ)⁻¹ • z) = z := nsmul_inv D _ hN z
    have hP : (t * n) • (ofPoint (η (((t * n : ℕ) : ℚ)⁻¹ • z)) : X.L.AlgPoints X.comm Ω) = 0 :=
      htr _ _ (by rw [← map_nsmul, hy', (hker _).2 hz])
    have h1 := h _ hP
    have h2 := hw (t * n) y _ hN hNy (by rw [hy']; exact hz)
    have h3 := RiemannForm.mul_eq_one_of_isLevelPairingValue_of_isLevelPairingValue_swap Ω X.f X.L X.comm X.bundle
      M hM (t * n) hN' _ _ hxN hP _ _ h2 h1
    rw [mul_one] at h3
    have h4 := hζ1 _ h3
    rw [← hy', psi_move, smul_smul, mul_comm]
    exact h4
  · have hPt : (t * n) • (show X.P Ω from toPoint P) = 0 := by
      have := congrArg toPoint hP
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul] at this
      exact this
    obtain ⟨y', hy'⟩ := hsur (show X.P Ω from toPoint P) (t * n) hN hPt
    have hNy' : (t * n) • y' ∈ D.Λ := (hker _).1 (by rw [map_nsmul, hy']; exact hPt)
    have h2 := hw (t * n) y' y hN hNy' hNy
    have hv : D.ψ ((t * (t * n)) • y') y = 0 := by
      rw [← smul_smul, ← psi_move]; exact (D.perf _).1 hNy' _ hty
    rw [hv, ofAdd_zero, map_one, Units.val_one] at h2
    have hP' : P = ofPoint (η y') := by rw [hy']; rfl
    rw [hP']; exact h2

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NumberField
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem pairingPolarisationKernel_holds : WeilPairingDeterminesKernel := by
  intro k _ _ D Ω _ _ _ X M η t ζ ht hM hker hsur hζ hw x
  have hT := mem_polarisationKernel_iff_of_pairing_torsion D X M η t ζ ht hM hker hsur hζ hw
  have mk := fun z : X.P Ω =>
    Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed Ω X.f X.L X.comm M hM (ofPoint z)
  have hfin := RiemannForm.finite_setOf_nonempty_pullback_translation_iso_of_finite_torsion Ω X.f X.L X.comm
    X.bundle M hM D.g X.dim 2 (by norm_num) (((RosatiCalculusLemmas.fin_tors (X := X) t ht).image ofPoint).subset ?_)
  swap
  · rintro Q ⟨⟨m, hm⟩, hQ⟩
    have hz : (2 ^ m) • (show X.P Ω from toPoint Q) = 0 := by
      have := congrArg toPoint hm
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul] at this
      exact this
    obtain ⟨y, hy⟩ := hsur _ (2 ^ m) (by positivity) hz
    have h2y : (2 ^ m) • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul, hy]; exact hz)
    have hK : MemPolarisationKernel X M (η y) := (mk (η y)).2 (by rw [hy]; exact hQ)
    have hty := (hT _ y (by positivity) h2y).1 hK
    refine ⟨toPoint Q, ?_, rfl⟩
    show t • (show X.P Ω from toPoint Q) = 0
    rw [← hy, ← map_nsmul, (hker _).2 hty]
  constructor
  · intro hx
    have hall : ∀ m : ℕ, ofPoint (m • x) ∈ {Q : X.L.AlgPoints X.comm Ω |
        Nonempty ((Scheme.Modules.pullback (RiemannForm.translation X.f X.L (toPoint Q))).obj M ≅ M)} :=
      fun m => (mk (m • x)).1 ((Cl.inK_iff_pairing_eq_zero hM (m • x)).2 fun T ψ y => by
        rw [map_nsmul, Cl.bil_nsmul_right, (Cl.inK_iff_pairing_eq_zero hM x).1 hx T ψ y, smul_zero])
    obtain ⟨a, b, hab, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hall
    have heq' : a • x = b • x := RelativeGroupLaw.AlgPoints.ofPoint_injective heq
    have h0 : (b - a) • x = 0 := by
      have h1 : (b - a) • x + a • x = a • x := by rw [← add_nsmul, Nat.sub_add_cancel hab.le, heq']
      simpa using h1
    obtain ⟨y, rfl⟩ := hsur x (b - a) (by omega) h0
    have hy : (b - a) • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul]; exact h0)
    rw [← map_nsmul, (hker _).2 ((hT _ y (by omega) hy).1 hx)]
  · intro htx
    obtain ⟨y, rfl⟩ := hsur x t ht htx
    have hty : t • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul]; exact htx)
    exact (hT t y ht hty).2 hty

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem Act_of (bc : AbelianSchemeBaseChangeExists) (hQ : LevelGroupActionPolarization.Quot) (hR : LevelGroupActionPolarization.RosatiPullbackIsogeny) (hPo : LevelGroupActionPolarization.PullPos)
    (hPa : LevelGroupActionPolarization.PullPair) : UnitaryShimuraModels.Act :=
  Act_of_quot_pol hQ (LevelGroupActionPolarization.pol_of (clCalc_of_bcEx bc) (LevelGroupActionPolarization.polPull_of (clCalc_of_bcEx bc) hR hPo hPa)
    (LevelGroupActionPolarization.polRoot_of (clCalc_of_bcEx bc) root_holds₃ (rosatiCalculus_of_clCalc (clCalc_of_bcEx bc)) LevelGroupActionPolarization.pairingPolarisationKernel_holds LevelGroupActionPolarization.pairCl_holds
      LevelGroupActionPolarization.pairDesc_holds LevelGroupActionPolarization.pullbackTensorPower_holds))

end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS UnitaryShimuraModels.Cl AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
open scoped MonoidalCategory

variable {R : Type} [CommRing R] {g : ℕ}
def bcP (X : AbS R g) {S : Type} [CommRing S] (φ : R →+* S) : AbS S g :=
  have hb := X.bundle.of_isPullback (IsPullback.of_hasPullback X.f (spm φ))
  ⟨pullback X.f (spm φ), pullback.snd _ _, X.L.baseChange _, RelativeGroupLaw.IsCommutative.baseChange _ X.comm, hb,
    fun s => by
      haveI := X.bundle.smooth
      haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := g)
      haveI : SmoothOfRelativeDimension g (pullback.snd X.f (spm φ)) := MorphismProperty.pullback_snd _ _
        (X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim)
      exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ g s (hb.connectedFibres s).nonempty⟩
theorem isBaseChange_pullback_fst (X : AbS R g) {S : Type} [CommRing S] (φ : R →+* S) : IsBC φ X (bcP X φ) (pullback.fst _ _) :=
  isBaseChange_of_isAdditiveOnPoints (X' := bcP X φ) (IsPullback.of_hasPullback X.f (spm φ)) (isAdditiveOnPoints_baseChange X.L _)
theorem hKfin : LevelStructurePoints.PolarisationKernelFinite := fun k _ _ _ f L M hM hK => kernelPts_finite_of_kernelTrivial k f L M hM hK
theorem hEul : LevelStructurePoints.EulerCharacteristicProperty := fun K _ _ f L hA 𝒦 M hM hK =>
  AbelianSchemePropertyBundle.eulerChar_sq_eq_one_of_kernelTrivial K f L hA 𝒦 M hM hK
section
variable {S : Type} [CommRing S] {φ : R →+* S} {X : AbS R g} {X' : AbS S g} {q : X'.A ⟶ X.A} (hb : IsBC φ X X' q)
  {M : X.A.Modules}
include hb
theorem kernelTrivial_pb (hM : Inv M) (hK : KernelTrivial X.f X.L M) : KernelTrivial X'.f X'.L (pb q M) :=
  KernelTrivial.pullback_of_isPullback φ hb.pb X.L X'.L hb.add M hM hK
theorem pos_pullback_baseChange (hp : Pos X M) : Pos X' (pb q M) := fun k _ _ sk => by
  rw [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback φ X.f X'.f q hb.pb M _ (Iso.refl _) k sk]
  exact hp k _
end
variable {X : AbS R g} {M : X.A.Modules} (hM : Inv M) (hK : KernelTrivial X.f X.L M) (hp : Pos X M)
include hM hK hp
theorem geomFibreH0Finrank_tensorPower (t : ℕ) (ht : 0 < t) (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) :
    Scheme.Modules.geomFibreH0Finrank X.f (tp M t) k sk = t ^ g - 1 + 1 := by
  have hb := isBaseChange_pullback_fst X sk
  obtain ⟨e⟩ := LevelStructurePoints.nonempty_pb_tp_iso_tp_pb (pullback.fst X.f (spm sk)) hM t
  exact (Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback sk X.f _ _ hb.pb (tp M t) _ e k (RingHom.id k)).symm.trans
    (LevelStructurePoints.finrank_pol hKfin hEul (invertible_pullback _ hM) (kernelTrivial_pb hb hM hK) (pos_pullback_baseChange hb hp) t ht k (RingHom.id k))
theorem closedImmersionBySections_tensorPower [IsNoetherianRing R] (t : ℕ) (ht : 4 ≤ t) : Scheme.Modules.ClosedImmersionBySections (tp M t) X.f := by
  haveI := X.bundle.proper
  haveI := X.bundle.smooth
  have hN := Scheme.Modules.finite_projective_sections_and_baseChange_of_vanishing
    X.f (tp M t) (fun x => (invertible_tensorPower hM t).exists_trivialization x) (fun K _ _ => by
      have hb := isBaseChange_pullback_fst X (algebraMap R K)
      have hb' := isBaseChange_pullback_fst (bcP X (algebraMap R K)) (algebraMap K (AlgebraicClosure K))
      haveI := (bcP X (algebraMap R K)).bundle.proper
      haveI : CompactSpace (bcP X (algebraMap R K)).A :=
        QuasiCompact.compactSpace_of_compactSpace (bcP X (algebraMap R K)).f
      obtain ⟨𝒲⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace (bcP X (algebraMap R K)).A
      obtain ⟨e1⟩ := LevelStructurePoints.nonempty_pb_tp_iso_tp_pb (pullback.fst X.f (spm (algebraMap R K))) hM t
      obtain ⟨e2⟩ := LevelStructurePoints.nonempty_pb_tp_iso_tp_pb (pullback.fst (bcP X (algebraMap R K)).f (spm (algebraMap K (AlgebraicClosure K))))
        (invertible_pullback (pullback.fst X.f (spm (algebraMap R K))) hM) t
      have h := (LevelStructurePoints.h0_pow hKfin (invertible_pullback _ (invertible_pullback _ hM)) (kernelTrivial_pb hb' (invertible_pullback _ hM) (kernelTrivial_pb hb hM hK))
        (pos_pullback_baseChange hb' (pos_pullback_baseChange hb hp)) t (by omega) _
        ((Scheme.Modules.pullback _).mapIso e1 ≪≫ e2 ≪≫ eqToIso (tensorPow_eq _ t).symm)).1
      exact ⟨𝒲, fun i => OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field
        (bcP X (algebraMap R K)).f 𝒲 _ (invertible_pullback _ (invertible_tensorPower hM t)).1 (AlgebraicClosure K) (fun j => h _ j) i⟩)
  refine X.bundle.closedImmersionBySections_of_forall_geometricFibre_of_finite_of_forall_isPullback _ (invertible_tensorPower hM t)
    (fun k _ _ sk => ?_) ?_ fun S' _ φ A' f' gA hg =>
      Scheme.Modules.exists_linearEquiv_tensorProduct_sections_pullback_of_isPullback X.f _ hN.2 S' φ A' f' gA hg
  · have hb := isBaseChange_pullback_fst X sk
    obtain ⟨e⟩ := LevelStructurePoints.nonempty_pb_tp_iso_tp_pb (pullback.fst X.f (spm sk)) hM t
    exact closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos k _ (bcP X sk).L (bcP X sk).comm
      (bcP X sk).bundle _ (invertible_pullback _ hM) (kernelTrivial_pb hb hM hK) (LevelStructurePoints.pos_sec (invertible_pullback _ hM) (pos_pullback_baseChange hb hp)) t ht _
      (e ≪≫ eqToIso (tensorPow_eq _ t).symm)
  · have happ : X.f.appLE ⊤ ⊤ le_top = X.f.appTop := (Scheme.Hom.app_eq_appLE X.f).symm
    have key : Scheme.TwoAffineOpenCover.moduleSectionsOfHom X.f (tp M t) ⊤ =
        Module.compHom Γ(tp M t, ⊤) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ X.f.appTop).hom := by
      show Module.compHom Γ(tp M t, ⊤) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ X.f.appLE ⊤ ⊤ le_top).hom = _
      rw [happ]
    obtain ⟨h1, -⟩ := hN
    rw [key] at h1
    exact h1
omit hM hK hp
theorem thetaTypeLocally_tensorPower {n t : ℕ} [NeZero t] (u : PolarisedAbelianScheme g (t ^ g - 1 + 1) n R) (M : u.A.Modules) (hM : Inv M)
    (hK : KernelTrivial u.f u.L M) (hn : 3 ≤ n) (hnu : IsUnit (n : R)) (hu : IsUnit (t : R)) (polarization_condition : u.pol = tp M t)
    (hs : IsSymmetric u.f u.L u.pol) : ThetaTypeLocally (fun _ : Fin g => t) R u := by
  have ht : 0 < t := NeZero.pos t
  refine thetaTypeLocally_of_rootedSymmetricOfType (fun _ : Fin g => t)
    (by simp [Nat.sub_add_cancel (Nat.pow_pos ht)]) hn hnu
    (by rw [Nat.sub_add_cancel (Nat.pow_pos ht), Nat.cast_pow]; exact hu.pow g) u ⟨hs, ?_, ?_⟩
  · obtain ⟨S', i1, i2, i3, i4, x, hhom, hsep, hmem⟩ :=
      AbelianSchemePropertyBundle.exists_etale_typeGroup_nsmul_eq_one_iff_of_isUnit u.L u.comm u.bundle g
        u.dim_fibre t ht hu (fun _ => t) fun _ => rfl
    refine ⟨S', i1, i2, i3, i4, x, hhom, hsep, fun R _ _ y => ?_⟩
    exact (memKernel_iff_nsmul_add_eq_one_of_kernelTrivial u.f u.L u.comm u.bundle M hM hK t 0
      (by omega) u.pol (eqToIso polarization_condition ≪≫ (ρ_ _).symm) R _ y).trans (hmem R y)
  · refine ⟨R, inferInstance, Algebra.id R, inferInstance, fun L' hmul => ?_⟩
    have hpb := IsPullback.of_hasPullback u.f (Spec.map (CommRingCat.ofHom (algebraMap R R)))
    refine ⟨pb (pullback.fst u.f _) M, t, 0, by omega, invertible_pullback _ hM,
      KernelTrivial.pullback_of_isPullback (algebraMap R R) hpb u.L L' (fun t' P Q => hmul _ t' P Q) M hM hK, ?_⟩
    obtain ⟨e2⟩ := LevelStructurePoints.nonempty_pb_tp_iso_tp_pb (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap R R)))) hM t
    exact LevelStructurePoints.locIso _ ((Scheme.Modules.pullback _).mapIso (eqToIso polarization_condition) ≪≫ e2 ≪≫ (ρ_ _).symm)

theorem finComb_eq (X : AbS R g) {T : SmallScheme₄} (t : T ⟶ Sp R) {m : ℕ} (x : Fin m → X.Pt t) (c : Fin m → ℕ) :
    (X.L.finComb t x c : X.Pt t) = ∑ i, c i • x i := by
  have pow_eq : ∀ (x : X.Pt t) (c : ℕ),
      (letI := X.L.pointGroup t; (show SchemeHomOver t X.f from x) ^ c) = c • x := by
    intro x c
    letI := X.L.pointGroup t
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [pow_succ, succ_nsmul]
      exact congrArg (fun z : X.Pt t => z + x) ih
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := ih (fun i => x i.succ) (fun i => c i.succ)
    rw [Fin.sum_univ_succ, ← h, ← pow_eq (x 0) (c 0)]
    unfold RelativeGroupLaw.finComb
    letI := X.L.pointGroup t
    rw [List.ofFn_succ, List.prod_cons]
    rfl
theorem card_tors (X : AbS R g) {k : Type} [Field k] [IsAlgClosed k] (sk : R →+* k) (n : ℕ) (hn : IsUnit (n : R)) :
    Nat.card {x : X.Pt (spm sk) // n • x = 0} = n ^ (2 * g) := by
  have hb := isBaseChange_pullback_fst X sk
  have h := RelativeGroupLaw.natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq (bcP X sk).L (bcP X sk).comm
    (bcP X sk).bundle g (bcP X sk).dim k n (by simpa using (hn.map sk).ne_zero)
  have ht : spm (algebraMap k k) ≫ spm sk = spm sk := by rw [LevelStructurePoints.specMap_algebraMap_self_eq_id, Category.id_comp]
  let θ : (bcP X sk).P k ≃+ X.Pt (spm sk) := AddEquiv.ofBijective _ ⟨Obj.pushforwardPoint_injective hb _ _ ht, Obj.exists_pu_eq hb _ _ _⟩
  rw [← h, ← Nat.card_congr (θ.toEquiv.subtypeEquiv (p := fun x => n • x = 0) fun x => by
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul, θ.map_eq_zero_iff])]
  exact Nat.card_congr ⟨fun x => ⟨RelativeGroupLaw.AlgPoints.ofPoint x.1,
      (RelativeGroupLaw.AlgPoints.mem_torsionBy_iff n _).2 x.2⟩,
    fun y => ⟨RelativeGroupLaw.AlgPoints.toPoint y.1, (RelativeGroupLaw.AlgPoints.mem_torsionBy_iff n _).1 y.2⟩,
    fun _ => rfl, fun _ => rfl⟩
theorem level [IsLocalRing R] (X : AbS R g) (n : ℕ) (hn : IsUnit (n : R)) (P : Fin (2 * g) → X.Pt (𝟙 _))
    (hP : ∀ i, n • P i = 0)
    (H : ∀ c c' : Fin (2 * g) → Fin n, ∑ i, (c i : ℕ) • P i = ∑ i, (c' i : ℕ) • P i → c = c')
    (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) :
    let F := fun c : Fin (2 * g) → Fin n => X.L.finComb (spm sk)
      (fun i => schemeHomOverComp (spm sk) (Category.comp_id _) (P i)) (fun i => (c i : ℕ))
    Function.Injective F ∧ ∀ Q : X.Pt (spm sk), n • Q = 0 → ∃ c, F c = Q := by
  intro F
  haveI := X.bundle.proper
  haveI : PreconnectedSpace (Sp R) := ⟨isPreconnected_of_forall (closedPoint R) fun y _ =>
    ⟨closure {y}, Set.subset_univ _, (IsLocalRing.specializes_closedPoint y).mem_closure, subset_closure rfl,
      isPreconnected_singleton.closure⟩⟩
  let r : X.Pt (𝟙 (Sp R)) →+ X.Pt (spm sk) := Pt.res X (spm sk) (Category.comp_id _)
  have hT : ∀ c : Fin (2 * g) → Fin n, n • ∑ i, (c i : ℕ) • P i = 0 := fun c => by
    rw [Finset.smul_sum]
    simp only [smul_comm n, hP, smul_zero, Finset.sum_const_zero]
  have e : ∀ c, F c = r (∑ i, (c i : ℕ) • P i) := fun c => by
    refine (finComb_eq X _ (fun i => r (P i)) _).trans ?_
    simp only [map_sum, map_nsmul]
  have hinj : Function.Injective F := fun c c' h => H c c'
    (X.L.eq_of_isTorsionPoint_of_comp_eq X.comm n hn (𝟙 _) _ _ (hT c) (hT c') (spm sk)
      (congrArg Subtype.val ((e c).symm.trans (h.trans (e c')))))
  refine ⟨hinj, fun Q hQ => ?_⟩
  let F' : (Fin (2 * g) → Fin n) → {x : X.Pt (spm sk) // n • x = 0} := fun c => ⟨F c, by
    rw [e, ← map_nsmul, hT, map_zero]⟩
  have hn0 : n ≠ 0 := by rintro rfl; simpa using hn
  have hcard := card_tors X sk n hn
  haveI : Finite {x : X.Pt (spm sk) // n • x = 0} := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hb : Function.Bijective F' := (Function.Injective.bijective_of_nat_card_le
    (fun c c' h => hinj (congrArg Subtype.val h)) (by rw [hcard]; simp [Nat.card_eq_fintype_card]))
  obtain ⟨c, hc⟩ := hb.2 ⟨Q, hQ⟩
  exact ⟨c, congrArg Subtype.val hc⟩
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS

theorem card_prim (H : Type) [AddCommGroup H] [Finite H] (l : ℕ) [hl : Fact l.Prime] :
    Nat.card {x : H // ∃ n : ℕ, l ^ n • x = 0} = l ^ (Nat.card H).factorization l := by
  obtain ⟨P⟩ : Nonempty (Sylow l (Multiplicative H)) := inferInstance
  haveI := Sylow.unique_of_normal P inferInstance
  rw [show Nat.card H = Nat.card (Multiplicative H) from rfl, ← P.card_eq_multiplicity]
  refine Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd fun x => ⟨fun ⟨n, hn⟩ => ?_, fun hx => ?_⟩)
  · have : IsPGroup l (Subgroup.zpowers (Multiplicative.ofAdd x)) := by
      rintro ⟨_, m, rfl⟩
      refine ⟨n, Subtype.ext ?_⟩
      show (Multiplicative.ofAdd x ^ m) ^ l ^ n = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ofAdd_nsmul, hn, ofAdd_zero, one_zpow]
    obtain ⟨Q, hQ⟩ := this.exists_le_sylow
    rw [Subsingleton.elim P Q]
    exact hQ (Subgroup.mem_zpowers _)
  · obtain ⟨n, hn⟩ := P.isPGroup' ⟨_, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩

variable {k : Type} [Field k] [NumberField k] {D : Dat k}
instance : CharZero D.O := by
  refine ⟨fun a b h => ?_⟩
  have : ((a : ℤ) - b) • (1 : D.O) = 0 := by simp [h]
  exact_mod_cast sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right one_ne_zero)
instance : Module.Finite ℤ D.Z :=
  Module.Finite.of_injective (Subring.center D.O).subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
instance : Module.Free ℤ D.Z := Module.free_of_finite_type_torsion_free'

theorem count_alg (dv : Div D) {M : Type} [AddCommGroup M] [Module D.O M] (j : (D.V ⧸ D.Λ) →ₗ[D.O] M)
    (hj : Function.Injective j) (hs : ∀ (x : M) (n : ℕ), 0 < n → n • x = 0 → ∃ y, j y = x)
    (h : Nat.card {x : M // (dv.c : D.O) • x = 0} ^ Module.finrank ℤ D.Z =
      (Algebra.norm ℤ dv.c).natAbs ^ (2 * D.g)) :
    Nat.card {x : T1 D dv.l dv.c // (dv.c : D.O) • x = 0} ^ Module.finrank ℤ D.Z =
      (dv.l ^ padicValNat dv.l (Algebra.norm ℤ dv.c).natAbs) ^ (2 * D.g) := by
  haveI := Fact.mk dv.prime
  let H : AddSubgroup M := (DistribSMul.toAddMonoidHom M (dv.c : D.O)).ker
  have hN : (Algebra.norm ℤ dv.c).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 dv.c_ne)
  have h' : Nat.card H ^ Module.finrank ℤ D.Z = (Algebra.norm ℤ dv.c).natAbs ^ (2 * D.g) := h
  haveI : Finite H := Nat.finite_of_card_ne_zero fun h0 => by
    rw [h0, zero_pow Module.finrank_pos.ne'] at h'
    exact pow_ne_zero _ hN h'.symm
  have e : Nat.card {x : T1 D dv.l dv.c // (dv.c : D.O) • x = 0} = Nat.card {x : H // ∃ n : ℕ, dv.l ^ n • x = 0} := by
    refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨⟨j x.1.1, ?_⟩, ?_⟩) ⟨fun x y h => ?_, ?_⟩)
    · show (dv.c : D.O) • j x.1.1 = 0
      rw [← map_smul, show (dv.c : D.O) • x.1.1 = 0 from congrArg Subtype.val x.2, map_zero]
    · obtain ⟨n, h1, -⟩ := x.1.2
      exact ⟨n, Subtype.ext (by show dv.l ^ n • j x.1.1 = 0; rw [← map_nsmul, h1, map_zero])⟩
    · exact Subtype.ext (Subtype.ext (hj (congrArg (fun z => z.1.1) h)))
    · rintro ⟨⟨x, hx⟩, n, hn⟩
      have hn' : dv.l ^ n • x = 0 := congrArg Subtype.val hn
      obtain ⟨y, rfl⟩ := hs x _ (pow_pos dv.prime.pos n) hn'
      have hy : (dv.c : D.O) • y = 0 := hj (by rw [map_smul, map_zero]; exact hx)
      refine ⟨⟨⟨y, n + 1, hj ?_, ?_⟩, Subtype.ext hy⟩, rfl⟩
      · rw [map_nsmul, pow_succ', mul_smul, hn', smul_zero, map_zero]
      · rw [pow_succ, mul_smul, hy, smul_zero]
  have := congrArg (fun m => m.factorization dv.l) h'
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at this
  rw [e, card_prim, ← pow_mul, ← pow_mul, mul_comm, this, Nat.factorization_def _ dv.prime, mul_comm]

section
variable {R : Type} [CommRing R] {g : ℕ}
def appHom (X : AbS R g) {T : SmallScheme₄} (t : T ⟶ Sp R) : End X →+* AddMonoid.End (X.Pt t) where
  toFun φ := Hom.app (End.h φ) t
  map_one' := AddMonoidHom.ext fun _ => Subtype.ext (Category.comp_id _)
  map_mul' φ ψ := AddMonoidHom.ext fun x => Hom.comp_app (End.h φ) (End.h ψ) t x
  map_zero' := AddMonoidHom.ext fun x => map_zero (Pt.res X x.1 x.2)
  map_add' φ ψ := AddMonoidHom.ext fun x => Hom.add_app (End.h φ) (End.h ψ) t x
@[reducible] def modPt {O : Type} [Ring O] {X : AbS R g} (ι : O →+* End X) {T : SmallScheme₄} (t : T ⟶ Sp R) :
    Module O (X.Pt t) := Module.compHom _ ((appHom X t).comp ι)
end

theorem count_geo (hD : DegCen) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (φ : K →+* Ω) (X : AbS K D.g) (ι : D.O →+* End X) (c : D.Z) (hc : c ≠ 0) :
    Nat.card {x : X.Pt (spm φ) // orderActionOnPoints ι (c : D.O) x = 0} ^ Module.finrank ℤ D.Z =
      (Algebra.norm ℤ c).natAbs ^ (2 * D.g) := by
  obtain ⟨X', q, hb⟩ := bc K Ω φ _ X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  let ι' : D.Z →+* End X' := (e.comp ι).comp (Subring.center D.O).subtype
  rw [← hD D.Z Ω D.g X' ι' c]
  congr 1
  obtain ⟨r, hr, c', hc'⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) c).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hc)
  have h1 : ι' (r * c') * ι' c = (r.natAbs ^ 2) • (1 : End X') := by
    rw [← map_mul, mul_assoc, mul_comm c', ← hc', nsmul_one, ← map_natCast ι']
    congr 1
    rw [eq_intCast, ← Int.cast_mul, ← Int.cast_natCast]; congr 1; simp [sq]
  have h2 : Hom.m (End.h (ι' c)) ≫ Hom.m (End.h (ι' (r * c'))) = X'.L.schemeNsmul (r.natAbs ^ 2) :=
    (congrArg (fun u => Hom.m (End.h u)) h1).trans (Hom.m_nsmul_id _)
  haveI : FormallyUnramified (Hom.m (End.h (ι' c)) ≫ Hom.m (End.h (ι' (r * c')))) := by
    rw [h2]
    exact X'.L.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing X'.comm _
      (IsUnit.mk0 _ (by exact_mod_cast pow_ne_zero 2 (Int.natAbs_ne_zero.2 hr)))
  haveI hu := FormallyUnramified.of_comp (Hom.m (End.h (ι' c))) (Hom.m (End.h (ι' (r * c'))))
  haveI := X'.bundle.proper
  haveI : LocallyOfFiniteType (Hom.m (End.h (ι' c)) ≫ X'.f) := by rw [Hom.over]; infer_instance
  haveI hf := locallyOfFiniteType_of_comp (Hom.m (End.h (ι' c))) X'.f
  haveI : FormallyUnramified (X'.L.endKerStr (End.h (ι' c)).1) := MorphismProperty.pullback_snd _ _ hu
  haveI : LocallyOfFiniteType (X'.L.endKerStr (End.h (ι' c)).1) := MorphismProperty.pullback_snd _ _ hf
  haveI : Etale (X'.L.endKerStr (End.h (ι' c)).1) := Etale.of_formallyUnramified_of_flat _
  rw [← (RelativeGroupLaw.isFinite_endKerStr_and_natCard_eq_endDegree_of_etale Ω X'.f X'.L (End.h (ι' c)).1).2.2]
  let θ := Equiv.ofBijective _ ⟨Obj.pushforwardPoint_injective hb (𝟙 _) _ (Category.id_comp _), Obj.exists_pu_eq hb _ _ _⟩
  refine (Nat.card_congr (θ.subtypeEquiv fun x => ?_)).symm
  have : orderActionOnPoints ι (c : D.O) (θ x) = θ (Hom.app (End.h (ι' c)) _ x) := Subtype.ext (by
    show (x.1 ≫ q) ≫ _ = (x.1 ≫ _) ≫ q
    rw [Category.assoc, Category.assoc]; exact congrArg _ (he _).symm)
  rw [this, ← map_zero (Obj.pu hb (𝟙 _) _ (Category.id_comp _))]
  exact θ.injective.eq_iff.symm
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS

variable {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]

theorem exA [HenselianLocalRing R] [Algebra.IsAlgebraic K Ω] : ∃ (A : ValuationSubring Ω) (ψ : R →+* A),
    IsLocalHom ψ ∧ A.subtype.comp ψ = algebraMap R Ω ∧ ∀ x, x ∈ A ↔ IsIntegral R x := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap R Ω)
  refine ⟨A, (algebraMap R Ω).codRestrict A.toSubring h, hl, rfl, ?_⟩
  let O₀ := A.comap (algebraMap K Ω)
  let φ : R →+* O₀ := (algebraMap R K).codRestrict O₀.toSubring fun r => by
    show algebraMap K Ω _ ∈ A
    rw [← IsScalarTower.algebraMap_apply]; exact h r
  have hs : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    rcases ValuationRing.isInteger_or_isInteger R x with ⟨a, rfl⟩ | ⟨b, hb⟩
    · exact ⟨a, rfl⟩
    · by_cases h0 : x = 0
      · exact ⟨0, Subtype.ext ((map_zero _).trans h0.symm)⟩
      have hu : IsUnit b := hl.1 b (IsUnit.of_mul_eq_one ⟨algebraMap K Ω x, hx⟩ (Subtype.ext (by
        show algebraMap R Ω b * algebraMap K Ω x = 1
        rw [IsScalarTower.algebraMap_apply R K Ω, hb, ← map_mul, inv_mul_cancel₀ h0, map_one])))
      obtain ⟨c, hc⟩ := hu.exists_right_inv
      refine ⟨c, Subtype.ext ?_⟩
      have := congrArg (algebraMap R K) hc
      rw [map_mul, map_one, hb] at this
      exact (eq_inv_of_mul_eq_one_right this).trans (inv_inv x)
  letI := φ.toAlgebra
  haveI : Module.Finite R O₀ := Module.Finite.of_surjective (Algebra.linearMap R O₀) hs
  haveI : HenselianLocalRing O₀ := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R)
  haveI : IsScalarTower R O₀ Ω := .of_algebraMap_eq fun r => IsScalarTower.algebraMap_apply R K Ω r
  intro x
  rw [(ValuationSubring.forall_mem_iff_isIntegral_and_eq_of_henselianLocalRing O₀ A fun _ => Iff.rfl).1]
  exact ⟨fun hx => isIntegral_trans x hx, fun hx => hx.tower_top⟩

@[reducible] def galPt {g : ℕ} (X : AbS K g) (Ω : Type) [Field Ω] [Algebra K Ω] :
    DistribMulAction (Ω ≃ₐ[K] Ω) (X.P Ω) where
  smul σ x := P.map X (σ : Ω →ₐ[K] Ω) x
  one_smul x := Subtype.ext ((congrArg (· ≫ x.1) (Spec.map_id _)).trans (Category.id_comp _))
  mul_smul σ τ x := Subtype.ext ((congrArg (· ≫ x.1) (specMap_comp₁₂ (τ : Ω →+* Ω) (σ : Ω →+* Ω))).trans
    (Category.assoc _ _ _))
  smul_zero σ := map_zero (P.map X (σ : Ω →ₐ[K] Ω))
  smul_add σ := map_add (P.map X (σ : Ω →ₐ[K] Ω))

variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem exJ {M : Type} [AddCommGroup M] [Module D.O M] (η : D.V →+ M) (h1 : ∀ (b : D.O) y, η (b • y) = b • η y)
    (h2 : ∀ y, η y = 0 ↔ y ∈ D.Λ) : ∃ j : (D.V ⧸ D.Λ) →ₗ[D.O] M, Function.Injective j ∧ ∀ y, j (D.Λ.mkQ y) = η y := by
  let η' : D.V →ₗ[D.O] M := ⟨η.toAddHom, h1⟩
  refine ⟨D.Λ.liftQ η' fun y hy => (h2 y).2 hy, ?_, fun _ => rfl⟩
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot _ _ _ fun y hy => (h2 y).1 hy

theorem inert_fix (hT : TateModuleUnipotence) (dv : Div D) [CharZero K] [Finite (ResidueField R)] [IsAlgClosure K Ω]
    (A : ValuationSubring Ω) (ψ : R →+* A) [IsLocalHom ψ] (hψ : A.subtype.comp ψ = algebraMap R Ω)
    (X : AbS K D.g) (ι : D.O →+* End X) (hl : IsUnit (dv.l : R)) :
    letI := modPt ι (spm (algebraMap K Ω))
    ∀ (j : (D.V ⧸ D.Λ) →ₗ[D.O] X.P Ω) (_ : Function.Injective j)
      (_ : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, j y = x)
      (_ : ∀ (σ : Ω ≃ₐ[K] Ω) (x : X.P Ω), dv.l ^ 2 • x = 0 → spm (σ : Ω →+* Ω) ≫ x.1 = x.1),
      ∀ τ ∈ A.inertiaSubgroupIn K, ∀ x : T1 D dv.l dv.c, spm (τ : Ω →+* Ω) ≫ (j x).1 = (j x).1 := by
  letI := modPt ι (spm (algebraMap K Ω))
  letI := galPt X Ω
  intro j hj hs h2 τ hτ x
  haveI : SMulCommClass (Ω ≃ₐ[K] Ω) D.O (X.P Ω) := ⟨fun σ b y => (Hom.app_res (End.h (ι b)) _ _ y).symm⟩
  haveI := Fact.mk dv.prime
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI := X.bundle.proper
  obtain ⟨p, hp⟩ := CharP.exists (ResidueField R)
  haveI := Fact.mk (CharP.char_is_prime (ResidueField R) p)
  have hpm : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hlp : dv.l.Coprime p := (Nat.coprime_primes dv.prime Fact.out).2 fun h => hpm (h ▸ hl)
  have hA : ∀ r : R, algebraMap K Ω (algebraMap R K r) ∈ A := fun r => by
    rw [← IsScalarTower.algebraMap_apply, ← hψ]; exact (ψ r).2
  have htop : A ≠ ⊤ := by
    intro h
    have hp0 : (p : Ω) ≠ 0 := by
      haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine hpm (IsLocalHom.map_nonunit (f := ψ) _ (IsUnit.of_mul_eq_one ⟨(p : Ω)⁻¹, show (p : Ω)⁻¹ ∈ A from h.symm ▸ ValuationSubring.mem_top _⟩ (Subtype.ext ?_)))
    rw [map_natCast]
    exact mul_inv_cancel₀ hp0
  obtain ⟨d, φ, hd, -, -, hw⟩ :=
    ValuationSubring.exists_isFrobeniusAt_pow_forall_inertiaSubgroupIn_conj_mul_pow_inv_wild_of_isDiscreteValuationRing
      p hpm A hA htop (⊥ : IntermediateField K Ω)
  have h2' : ∀ (σ : Ω ≃ₐ[K] Ω) (x : X.P Ω), dv.l ^ 2 • x = 0 → σ • x = x := fun σ x hx => Subtype.ext (h2 σ x hx)
  obtain ⟨N, hN⟩ := unip (M := X.P Ω) hT dv.l (2 * D.g) (p ^ d)
    (le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hd.ne' p)) (fun n => by
      rw [← LevelStructurePoints.card_tors X (algebraMap K Ω) _ (pow_ne_zero n dv.prime.ne_zero)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        rw [Submodule.mem_torsionBy_iff, natCast_zsmul])) τ φ (h2' τ) (fun n y hy => by
      have e : φ * τ = (φ * τ * φ⁻¹ * (τ ^ p ^ d)⁻¹) * (τ ^ p ^ d * φ) := by group
      rw [e, mul_smul]
      set z := (τ ^ p ^ d * φ) • y
      have hz : dv.l ^ n • z = 0 := by rw [← smul_comm, hy, smul_zero]
      obtain ⟨L, z', hL, hz', -, -⟩ := ptField X.f z.1 z.2
      obtain ⟨a, ha⟩ := (hw τ hτ).2.2 (IntermediateField.normalClosure K L Ω)
      refine wild_fix dv.l p hlp _ (fun u hu => h2' _ u (by rw [sq, mul_smul, hu, smul_zero])) n a z hz
        (Subtype.ext ?_)
      show spm _ ≫ z.1 = z.1
      rw [← hz', ← Category.assoc, ← specMap_comp₁₂]
      congr 2
      ext b
      exact ha b (IntermediateField.le_normalClosure L b.2))
  exact congrArg Subtype.val (fix_T1 dv j hj hs τ N hN x)
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
open AbS

variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem core (hT : TateModuleUnipotence) (hI : InertLift) (hSP : SpecialProper) (hD : DegCen) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (dv : Div D)
    {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω] [HenselianLocalRing R]
    [CharZero K] [Finite (ResidueField R)] [IsAlgClosure K Ω]
    (X : AbS K D.g) (ι : D.O →+* End X) (η : D.V →+ X.P Ω) (hl : IsUnit (dv.l : R))
    (h1 : ∀ (b : D.O) y, η (b • y) = orderActionOnPoints ι b (η y)) (h2 : ∀ y, η y = 0 ↔ y ∈ D.Λ)
    (h3 : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, η y = x)
    (h4 : ∀ (σ : Ω ≃ₐ[K] Ω) (x : X.P Ω), dv.l ^ 2 • x = 0 → spm (σ : Ω →+* Ω) ≫ x.1 = x.1) :
    ∃ (Y : AbS R D.g) (gY : X.A ⟶ Y.A), IsBC (algebraMap R K) Y X gY := by
  letI := modPt ι (spm (algebraMap K Ω))
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  haveI := X.bundle.proper
  obtain ⟨j, hj, hjη⟩ := exJ η h1 h2
  have hs : ∀ (x : X.P Ω) (n : ℕ), 0 < n → n • x = 0 → ∃ y, j y = x := fun x n hn hx =>
    (h3 x n hn hx).elim fun y hy => ⟨_, (hjη y).trans hy⟩
  obtain ⟨A, ψ, hloc, hψ, hA⟩ := exA (R := R) (K := K) (Ω := Ω)
  have hfix := inert_fix hT dv A ψ hψ X ι hl j hj hs h4
  have hcount := count_alg dv j hj hs (count_geo hD bc bh (algebraMap K Ω) X ι dv.c dv.c_ne)
  have hfin : Finite {x : D.V ⧸ D.Λ // dv.l • x = 0} := by
    haveI : Finite {x : X.Pt (spm (algebraMap K Ω)) // dv.l • x = 0} := Nat.finite_of_card_ne_zero (by
      rw [LevelStructurePoints.card_tors X _ _ dv.prime.ne_zero]; exact pow_ne_zero _ dv.prime.ne_zero)
    exact Finite.of_injective (fun x => (⟨j x.1, by rw [← map_nsmul, x.2, map_zero]⟩ :
      {x : X.Pt (spm (algebraMap K Ω)) // dv.l • x = 0})) fun x y h => Subtype.ext (hj (congrArg Subtype.val h))
  obtain ⟨B, gB, LB, e, hN, hc, he, hm⟩ :=
    RelativeGroupLaw.exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
      (R := R) K X.L X.bundle
  replace hc : LB.IsCommutative := hc
  haveI := hN.smooth
  haveI := hN.separated
  haveI := hN.quasiCompact
  let q : X.A ⟶ B := inv e.1 ≫ pullback.fst _ _
  have e2 : inv e.1 ≫ pullback.snd gB (specGenericFibreInclusion R K) = X.f := by
    rw [IsIso.inv_comp_eq, e.2]
  have p : IsPullback q X.f gB (spm (algebraMap R K)) := by
    have := (IsPullback.of_horiz_isIso (fst := inv e.1) (snd := X.f) (g := 𝟙 _)
      ⟨e2.trans (Category.comp_id _).symm⟩).paste_horiz (IsPullback.of_hasPullback gB (specGenericFibreInclusion R K))
    rwa [Category.id_comp] at this
  have had : IsAdditiveOnPoints LB X.L q := by
    intro T t' t x' y' x y hx hy
    let u : SchemeHomOver t' X.f → SchemeHomOver t' (pullback.snd gB (specGenericFibreInclusion R K)) :=
      fun z => ⟨z.1 ≫ inv e.1, by rw [Category.assoc, e2, z.2]⟩
    have hu : ∀ z, NeronModelInfra.schemeHomOverComp (u z) e = z := fun z => Subtype.ext (by simp [u])
    have := hm t' (u x') (u y')
    rw [hu, hu] at this
    rw [← this, ← isAdditiveOnPoints_baseChange LB _ t' t (u x') (u y') x y (hx.trans (Category.assoc _ _ _).symm)
      (hy.trans (Category.assoc _ _ _).symm)]
    exact (Category.assoc _ _ _).trans (congrArg _ (IsIso.hom_inv_id_assoc _ _))
  obtain ⟨act, hact, hq⟩ := neron_act hN LB X p had ι
  obtain ⟨d, hd⟩ := RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing LB
  obtain rfl : d = D.g := by
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := d)
    haveI : SmoothOfRelativeDimension d X.f := MorphismProperty.of_isPullback p hd
    have := (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq X.f d (closedPoint K)
      (X.bundle.connectedFibres _).nonempty).symm.trans (X.dim _)
    exact_mod_cast this
  have ht : spm (algebraMap K Ω) ≫ spm (algebraMap R K) = spm (algebraMap R Ω) := by
    rw [← specMap_comp₁₂, ← IsScalarTower.algebraMap_eq]
  let β := had.hom hc X.comm p.w _ _ ht
  let gen : AdditivePoints LB hc (spm ψ) →+ AdditivePoints LB hc (spm (algebraMap R Ω)) :=
    AdditivePoints.res LB hc (spm A.subtype) (by rw [← specMap_comp₁₂, hψ])
  have hgen : Function.Injective gen := fun x y h => by
    haveI : IsDominant (spm A.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical A.subtype).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 A.subtype_injective]; exact bot_le)⟩
    exact Subtype.ext (ext_of_isDominant_of_isSeparated gB (x.2.trans y.2.symm) (spm A.subtype)
      (congrArg Subtype.val h))
  choose s hsx using fun x : T1 D dv.l dv.c =>
    extend_pt A hA hI hN p.w ψ hψ (j x).1 (j x).2 fun τ hτ => hfix τ hτ x
  have hs' : ∀ x, gen (s x) = β (j x) := fun x => Subtype.ext (hsx x)
  let s' : T1 D dv.l dv.c →+ AdditivePoints LB hc (spm ψ) := AddMonoidHom.mk' s fun x y => hgen (by
    rw [hs', Submodule.coe_add, map_add]
    exact (map_add β _ _).trans ((congrArg₂ (· + ·) (hs' x) (hs' y)).symm.trans (map_add gen _ _).symm))
  let χ := ResidueField.map ψ
  have hχc : χ.comp (residue R) = (residue A).comp ψ := ResidueField.map_comp_residue ψ
  let sp : AdditivePoints LB hc (spm ψ) →+ AdditivePoints LB hc (spm χ ≫ spm (residue R)) :=
    AdditivePoints.res LB hc (spm (residue A)) (by rw [← specMap_comp₁₂, ← specMap_comp₁₂, hχc])
  have hχ : χ.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (residue R) χ ?_
    rw [hχc]
    refine RingHom.IsIntegral.trans _ _ (fun a => ?_) (RingHom.isIntegral_of_surjective _ residue_surjective)
    obtain ⟨P, hP, hP'⟩ := (hA a).1 a.2
    exact ⟨P, hP, A.subtype_injective (by rw [Polynomial.hom_eval₂, hψ, map_zero]; exact hP')⟩
  haveI := A.isAlgClosed_residueField
  have hβ : Function.Injective β := fun x y h =>
    Subtype.ext (p.hom_ext (congrArg Subtype.val h) (x.2.trans y.2.symm))
  have hY : AbelianSchemePropertyBundle R gB := by
    refine RelativeGroupLaw.abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper K LB hN
      (AbelianSchemePropertyBundle.of_isPullback X.bundle (g := e.1) (ι := 𝟙 _) ?_) fun G₁ i₁ _ h₁ =>
        spec_proper hSP dv χ hχ gB LB hc act hact (sp.comp s') ?_ hcount ?_ (fun b x => ?_)
          (T1_div _ dv.prime _ hfin) G₁ i₁ h₁
    · exact IsPullback.of_horiz_isIso ⟨by rw [e.2]; simp⟩
    · have := (hl.map ((residue A).comp ψ)).ne_zero
      rwa [map_natCast] at this
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨n, hn, -⟩ := x.2
      have hn' : dv.l ^ n • x = 0 := Subtype.ext hn
      have h0 : s' x = 0 := LB.eq_of_isTorsionPoint_of_comp_eq hc (dv.l ^ n) (by rw [Nat.cast_pow]; exact hl.pow n)
        (spm ψ) (s' x) (0 : AdditivePoints LB hc (spm ψ)) ((map_nsmul s' _ _).symm.trans (by rw [hn', map_zero]; rfl))
        (nsmul_zero (M := AdditivePoints LB hc (spm ψ)) _) (spm (residue A))
        (congrArg Subtype.val (hx.trans (map_zero sp).symm))
      have h5 : β (j x) = β 0 := (hs' x).symm.trans ((congrArg gen h0).trans ((map_zero gen).trans (map_zero β).symm))
      exact Subtype.ext (hj ((hβ h5).trans (map_zero j).symm))
    · have : s (b • x) = NeronModelInfra.schemeHomOverComp (s x) (act b) := hgen (Subtype.ext (by
        refine (hsx _).trans ?_
        show _ = spm A.subtype ≫ (s x).1 ≫ (act b).1
        rw [reassoc_of% (hsx x), hq, Submodule.coe_smul, map_smul]
        exact Category.assoc _ _ _))
      show _ ≫ (s (b • x)).1 = (_ ≫ (s x).1) ≫ _
      rw [this]; exact (Category.assoc _ _ _).symm
  let Y : AbS R D.g := ⟨B, gB, LB, hc, hY, fun y =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq gB D.g y (hY.connectedFibres y).nonempty⟩
  exact ⟨Y, q, isBaseChange_of_isAdditiveOnPoints (X := Y) p had⟩

theorem goodRed (hT : TateModuleUnipotence) (hI : InertLift) (hSP : SpecialProper) (hD : DegCen) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) :
    GoodRed := by
  intro k _ _ D dv O _ _ _ _ _ _ K Ω _ _ _ _ _ _ X ι η hl h1 h2 h3
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  haveI := HenselianLocalRing.of_isAdicComplete_maximalIdeal O
  haveI := X.bundle.proper
  haveI : Finite {x : X.Pt (spm (algebraMap K Ω)) // dv.l ^ 2 • x = 0} := Nat.finite_of_card_ne_zero (by
    rw [LevelStructurePoints.card_tors X _ _ (pow_ne_zero _ dv.prime.ne_zero)]; exact pow_ne_zero _ (pow_ne_zero _ dv.prime.ne_zero))
  choose L z hL hz _ _ using fun x : {x : X.Pt (spm (algebraMap K Ω)) // dv.l ^ 2 • x = 0} =>
    ptField X.f x.1.1 x.1.2
  let K' : IntermediateField K Ω := ⨆ x, L x
  haveI : FiniteDimensional K K' := IntermediateField.finiteDimensional_iSup_of_finite
  letI : Algebra O K' := ((algebraMap K K').comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K K' := .of_algebraMap_eq fun _ => rfl
  let S := integralClosure O K'
  haveI : IsFractionRing S K' := integralClosure.isFractionRing_of_finite_extension K K'
  haveI : Module.Finite O S := IsIntegralClosure.finite O K K' _
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain O K K'
  haveI : IsLocalRing S := HenselianLocalRing.isLocalRing_of_isDomain_of_moduleFinite (R := O)
  haveI : FaithfulSMul O K' := (faithfulSMul_iff_algebraMap_injective O K').2
    ((algebraMap K K').injective.comp (IsFractionRing.injective O K))
  haveI : IsLocalHom (algebraMap O S) := inferInstance
  haveI : IsDiscreteValuationRing S := by
    have hnf : ¬IsField S := fun h => IsDiscreteValuationRing.not_isField O
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective O S) h)
    exact ((IsDiscreteValuationRing.TFAE S hnf).out 3 1).1 (inferInstance : IsDedekindDomain S)
  haveI : HenselianLocalRing S := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := O)
  haveI : Finite (ResidueField S) := Module.finite_of_finite (ResidueField O)
  haveI : IsAlgClosure K' Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨X', gX, hb⟩ := bc K K' (algebraMap K K') _ X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have ht : spm (algebraMap K' Ω) ≫ spm (algebraMap K K') = spm (algebraMap K Ω) := by
    rw [← specMap_comp₁₂, ← IsScalarTower.algebraMap_eq]
  let θ : X'.P Ω ≃+ X.P Ω := AddEquiv.ofBijective _ ⟨Obj.pushforwardPoint_injective hb _ _ ht, Obj.exists_pu_eq hb _ _ _⟩
  have hθ : ∀ x, (θ x).1 = x.1 ≫ gX := fun _ => rfl
  obtain ⟨Y, gY, hY⟩ := core hT hI hSP hD bc bh dv (R := S) X' (e.comp ι) (θ.symm.toAddMonoidHom.comp η)
    (by simpa using hl.map (algebraMap O S)) (fun b y => θ.injective (by
      have h := θ.apply_symm_apply (η y)
      refine (θ.apply_symm_apply _).trans ((h1 b y).trans (Subtype.ext ?_))
      rw [← h, hθ, Hom.app_val, Hom.app_val, hθ, Category.assoc, Category.assoc]
      exact congrArg _ (he _).symm))
    (fun y => by rw [← h2]; exact θ.symm.map_eq_zero_iff)
    (fun x n hn hx => (h3 (θ x) n hn (by rw [← map_nsmul, hx, map_zero])).elim fun y hy =>
      ⟨y, θ.symm_apply_eq.2 hy⟩)
    (fun σ x hx => by
      let x₀ : {x : X.Pt (spm (algebraMap K Ω)) // dv.l ^ 2 • x = 0} := ⟨θ x, by rw [← map_nsmul, hx, map_zero]⟩
      refine hb.pb.hom_ext ?_ ?_
      · rw [Category.assoc, ← hθ, show (θ x).1 = _ from (hz x₀).symm, ← Category.assoc, ← specMap_comp₁₂]
        congr 2
        ext a
        exact σ.commutes ⟨a.1, le_iSup L x₀ a.2⟩
      · rw [Category.assoc, x.2, ← specMap_comp₁₂]
        congr 1
        ext a
        exact σ.commutes a)
  exact ⟨K', inferInstance, S.toSubring, inferInstanceAs (IsDiscreteValuationRing S),
    inferInstanceAs (IsFractionRing S K'), algebraMap O S, inferInstanceAs (IsLocalHom (algebraMap O S)),
    Y, X', gX, gY, rfl, hb, hY⟩
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
section
namespace UnitaryShimuraModels
theorem goodRed_of_specialProper_of_degCen (hSP : SpecialProper) (hD : DegCen) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) : GoodRed :=
  GoodReductionCriterion₂.goodRed (fun g _ ha hf _ hm _ hn =>
      TateModule.sub_one_pow_rep_eq_zero_of_pow_sub_one_pow_eq_zero_of_forall_torsionBy_smul_eq g ha hf hm hn)
    (fun _ _ _ _ _ _ M _ A τ h => ValuationSubring.exists_mem_inertiaSubgroupIn_restrictNormal_eq M A τ h)
    hSP hD bc bh
end UnitaryShimuraModels
end
