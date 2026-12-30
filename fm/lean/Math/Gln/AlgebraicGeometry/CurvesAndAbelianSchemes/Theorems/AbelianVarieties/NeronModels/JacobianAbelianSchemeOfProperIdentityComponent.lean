import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentGeometricallyConnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Completion.FiniteModuleAdicComplete
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.FiniteOfProper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.ZariskiConnectedness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proper.ChowLemma
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.AdicCompletionLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.AdicCompletion.Noetherian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.Uniqueness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.AbelianSchemeIsNeronModel
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace

noncomputable section

universe u

namespace ClosedFibreIdentityComponent

section Maps

variable {R : Type u} [CommRing R] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of R)}
  (LN : RelativeGroupLaw R gN)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t gN) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) =
      LN.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := LN.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) *
      GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    show LN.mul t' _ _ = LN.one t'
    rw [← LN.mul_natural t t' ψ hψ, LN.inv_mul_cancel, LN.one_natural]
  exact eq_inv_of_mul_eq_one_left h

theorem one_coe_eq {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of K)) :
    (L.one s).1 = s ≫ (L.one (𝟙 _)).1 := by
  have h := L.one_natural (𝟙 _) s s (Category.comp_id s)
  rw [← h, GoodReductionJacobian.schemeHomOverComp_coe]

theorem range_one_coe_subset {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} (L : RelativeGroupLaw K f) {T : Scheme.{u}}
    (s : T ⟶ Spec (CommRingCat.of K)) :
    Set.range (L.one s).1 ⊆ {(L.one (𝟙 _)).1 (IsLocalRing.closedPoint K)} := by
  rw [one_coe_eq L s]
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply]
  show (L.one (𝟙 _)).1 (s z) ∈ _
  rw [show s z = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
  exact Set.mem_singleton _

end Maps

section OpenSet

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
  [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  [IsClosedImmersion ι]

local notation "ptK" => 𝟙 (Spec (CommRingCat.of K))

abbrev p : pullback g ι ⟶ B := pullback.fst g ι

abbrev Lι : RelativeGroupLaw K (pullback.snd g ι) := LB.baseChange ι

abbrev eι : ↥(pullback g ι) := ((Lι LB ι).one ptK).1 (IsLocalRing.closedPoint K)

def idC : Set ↥(pullback g ι) := connectedComponent (eι LB ι)

theorem exists_idComp :
    ∃ (G₀ : Scheme.{u}) (i₀ : G₀ ⟶ pullback g ι) (L₀ : RelativeGroupLaw K (i₀ ≫ pullback.snd g ι)),
      IsOpenImmersion i₀ ∧ Set.range i₀ = idC LB ι ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver t (i₀ ≫ pullback.snd g ι)),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y)
            (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)) =
          (Lι LB ι).mul t
            (NeronModelInfra.schemeHomOverComp x
              (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)))
            (NeronModelInfra.schemeHomOverComp y
              (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)))) := by
  obtain ⟨G₀, i₀, L₀, hopen, -, -, -, -, hrange, -, hhom, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
      K (Lι LB ι)
  exact ⟨G₀, i₀, L₀, hopen, hrange, fun t x y => hhom t x y⟩

theorem isOpen_idC : IsOpen (idC LB ι) := by
  obtain ⟨G₀, i₀, -, hopen, hrange, -⟩ := exists_idComp LB ι
  rw [← hrange]
  exact i₀.isOpenEmbedding.isOpen_range

theorem fibreUnit_mem_identityComponent : eι LB ι ∈ idC LB ι := mem_connectedComponent

def W : Set B := (p ι '' (idC LB ι)ᶜ)ᶜ

theorem isOpen_W : IsOpen (W LB ι) := by
  rw [W, isOpen_compl_iff]
  exact (p ι).isClosedMap _ (isOpen_idC LB ι).isClosed_compl

theorem mem_W_iff (b : B) : b ∈ W LB ι ↔ ∀ c : ↥(pullback g ι), p ι c = b → c ∈ idC LB ι := by
  simp only [W, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
  exact ⟨fun h c hc => by_contra fun hn => h c hn hc, fun h c hn hc => hn (h c hc)⟩

theorem preimage_W : p ι ⁻¹' W LB ι = idC LB ι := by
  ext c
  rw [Set.mem_preimage, mem_W_iff]
  constructor
  · intro h; exact h c rfl
  · intro hc c' hc'
    rw [(p ι).isClosedEmbedding.injective hc']
    exact hc

theorem compl_range_subset_W : (Set.range (p (g := g) ι))ᶜ ⊆ W LB ι := by
  intro b hb
  rw [mem_W_iff]
  intro c hc
  exact absurd ⟨c, hc⟩ hb

def U₀ : B.Opens := ⟨W LB ι, isOpen_W LB ι⟩

abbrev U : Scheme.{u} := (U₀ LB ι : Scheme.{u})

abbrev ιU : U LB ι ⟶ B := (U₀ LB ι).ι

abbrev gU : U LB ι ⟶ Spec (CommRingCat.of R) := ιU LB ι ≫ g

theorem range_ιU : Set.range (ιU LB ι) = W LB ι := (U₀ LB ι).range_ι

end OpenSet

section Stable

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
  [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  [IsClosedImmersion ι]

local notation "ptK" => 𝟙 (Spec (CommRingCat.of K))

variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

abbrev ψ : pullback t ι ⟶ T := pullback.fst t ι

abbrev tι : pullback t ι ⟶ Spec (CommRingCat.of K) := pullback.snd t ι

theorem ψ_t : ψ ι t ≫ t = tι ι t ≫ ι := pullback.condition

def res (x : SchemeHomOver t g) : SchemeHomOver (tι ι t) (pullback.snd g ι) :=
  RelativeGroupLaw.baseChangePointOfBase ι
    (GoodReductionJacobian.schemeHomOverComp (ψ ι t) (ψ_t ι t) x)

theorem res_coe_p (x : SchemeHomOver t g) : (res ι t x).1 ≫ p ι = ψ ι t ≫ x.1 := by
  rw [res, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst,
    GoodReductionJacobian.schemeHomOverComp_coe]

theorem toBase_res (x : SchemeHomOver t g) :
    RelativeGroupLaw.baseChangePointToBase ι (res ι t x) =
      GoodReductionJacobian.schemeHomOverComp (ψ ι t) (ψ_t ι t) x :=
  RelativeGroupLaw.baseChangePointToBase_ofBase ι _

theorem res_mul (x y : SchemeHomOver t g) :
    res ι t (LB.mul t x y) = (Lι LB ι).mul (tι ι t) (res ι t x) (res ι t y) := by
  apply (RelativeGroupLaw.baseChangePointEquiv ι (tι ι t)).injective
  show RelativeGroupLaw.baseChangePointToBase ι _ = RelativeGroupLaw.baseChangePointToBase ι _
  rw [RelativeGroupLaw.baseChangePointToBase_mul, toBase_res, toBase_res, toBase_res,
    LB.mul_natural]

theorem res_one : res ι t (LB.one t) = (Lι LB ι).one (tι ι t) := by
  apply (RelativeGroupLaw.baseChangePointEquiv ι (tι ι t)).injective
  show RelativeGroupLaw.baseChangePointToBase ι _ = RelativeGroupLaw.baseChangePointToBase ι _
  rw [RelativeGroupLaw.baseChangePointToBase_one, toBase_res, LB.one_natural]

theorem res_inv (x : SchemeHomOver t g) :
    res ι t (LB.inv t x) = (Lι LB ι).inv (tι ι t) (res ι t x) := by
  apply (RelativeGroupLaw.baseChangePointEquiv ι (tι ι t)).injective
  show RelativeGroupLaw.baseChangePointToBase ι _ = RelativeGroupLaw.baseChangePointToBase ι _
  rw [RelativeGroupLaw.baseChangePointToBase_inv, toBase_res, toBase_res, inv_natural]

theorem range_subset_W_iff (x : SchemeHomOver t g) :
    Set.range x.1 ⊆ W LB ι ↔ Set.range (res ι t x).1 ⊆ idC LB ι := by
  constructor
  · intro h
    rintro _ ⟨w, rfl⟩
    have hw : p ι ((res ι t x).1 w) ∈ W LB ι := by
      rw [← Scheme.Hom.comp_apply, res_coe_p, Scheme.Hom.comp_apply]
      exact h ⟨_, rfl⟩
    exact (mem_W_iff LB ι _).mp hw _ rfl
  · intro h
    rintro _ ⟨z, rfl⟩
    rw [mem_W_iff]
    intro c hc

    have hz : z ∈ Set.range (ψ ι t) := by
      rw [Scheme.Pullback.range_fst]
      show t z ∈ Set.range ι
      have h1 : t z = g (x.1 z) := by rw [← Scheme.Hom.comp_apply, x.2]
      rw [h1, ← hc, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    obtain ⟨z', rfl⟩ := hz
    have h2 : p ι ((res ι t x).1 z') = x.1 (ψ ι t z') := by
      rw [← Scheme.Hom.comp_apply, res_coe_p, Scheme.Hom.comp_apply]
    rw [(p ι).isClosedEmbedding.injective (hc.trans h2.symm)]
    exact h ⟨z', rfl⟩

theorem range_mul_subset_W (x y : SchemeHomOver t g) (hx : Set.range x.1 ⊆ W LB ι)
    (hy : Set.range y.1 ⊆ W LB ι) : Set.range (LB.mul t x y).1 ⊆ W LB ι := by
  rw [range_subset_W_iff] at hx hy ⊢
  rw [res_mul]
  obtain ⟨G₀, i₀, L₀, hopen, hrange, hhom⟩ := exists_idComp LB ι
  haveI := hopen

  let a : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) :=
    ⟨IsOpenImmersion.lift i₀ (res ι t x).1 (by rw [hrange]; exact hx), by
      rw [IsOpenImmersion.lift_fac_assoc]; exact (res ι t x).2⟩
  let b : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) :=
    ⟨IsOpenImmersion.lift i₀ (res ι t y).1 (by rw [hrange]; exact hy), by
      rw [IsOpenImmersion.lift_fac_assoc]; exact (res ι t y).2⟩
  have ha : NeronModelInfra.schemeHomOverComp a
      (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)) = res ι t x :=
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have hb : NeronModelInfra.schemeHomOverComp b
      (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)) = res ι t y :=
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have h := hhom (tι ι t) a b
  rw [ha, hb] at h
  rw [← h, NeronModelInfra.schemeHomOverComp_coe, Scheme.Hom.comp_base, TopCat.coe_comp,
    ← hrange]
  exact Set.range_comp_subset_range _ _

theorem range_one_subset_W : Set.range (LB.one t).1 ⊆ W LB ι := by
  rw [range_subset_W_iff, res_one]
  exact (range_one_coe_subset (Lι LB ι) _).trans (Set.singleton_subset_iff.mpr (fibreUnit_mem_identityComponent LB ι))

theorem range_inv_subset_W (x : SchemeHomOver t g) (hx : Set.range x.1 ⊆ W LB ι) :
    Set.range (LB.inv t x).1 ⊆ W LB ι := by
  rw [range_subset_W_iff] at hx ⊢
  rw [res_inv]
  obtain ⟨G₀, i₀, L₀, hopen, hrange, hhom⟩ := exists_idComp LB ι
  haveI := hopen
  letI := L₀.pointGroup (tι ι t)
  letI := (Lι LB ι).pointGroup (tι ι t)
  let a : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) :=
    ⟨IsOpenImmersion.lift i₀ (res ι t x).1 (by rw [hrange]; exact hx), by
      rw [IsOpenImmersion.lift_fac_assoc]; exact (res ι t x).2⟩

  let φ : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) →* SchemeHomOver (tι ι t) (pullback.snd g ι) :=
    MonoidHom.mk' (fun c => NeronModelInfra.schemeHomOverComp c
      (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι))) (fun c d => hhom _ c d)
  have ha : φ a = res ι t x := Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have h : φ a⁻¹ = (res ι t x)⁻¹ := by rw [map_inv, ha]
  change Set.range ((res ι t x)⁻¹).1 ⊆ idC LB ι
  rw [← h]
  show Set.range ((a⁻¹).1 ≫ i₀) ⊆ idC LB ι
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, ← hrange]
  exact Set.range_comp_subset_range _ _

end Stable

section Law

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
  [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  [IsClosedImmersion ι]

def toB {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t (gU LB ι)) :
    SchemeHomOver t g :=
  ⟨x.1 ≫ ιU LB ι, by rw [Category.assoc]; exact x.2⟩

@[scoped simp]
theorem toB_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t (gU LB ι)) : (toB LB ι x).1 = x.1 ≫ ιU LB ι := rfl

theorem toB_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} :
    Function.Injective (toB LB ι (T := T) (t := t)) := by
  intro x y h
  exact Subtype.ext ((cancel_mono (ιU LB ι)).mp (congrArg Subtype.val h))

theorem toB_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (φ : T' ⟶ T) (hφ : φ ≫ t = t')
    (x : SchemeHomOver t (gU LB ι)) :
    toB LB ι (GoodReductionJacobian.schemeHomOverComp φ hφ x) =
      GoodReductionJacobian.schemeHomOverComp φ hφ (toB LB ι x) :=
  Subtype.ext (Category.assoc _ _ _)

theorem range_toB_subset {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t (gU LB ι)) : Set.range (toB LB ι x).1 ⊆ W LB ι := by
  rw [toB_coe, Scheme.Hom.comp_base, TopCat.coe_comp, ← range_ιU LB ι]
  exact Set.range_comp_subset_range _ _

def liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t g)
    (hy : Set.range y.1 ⊆ W LB ι) : SchemeHomOver t (gU LB ι) :=
  ⟨IsOpenImmersion.lift (ιU LB ι) y.1 (by rw [range_ιU]; exact hy), by
    rw [IsOpenImmersion.lift_fac_assoc]; exact y.2⟩

@[scoped simp]
theorem toB_liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t g)
    (hy : Set.range y.1 ⊆ W LB ι) : toB LB ι (liftPt LB ι y hy) = y :=
  Subtype.ext (IsOpenImmersion.lift_fac _ _ _)

def mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (gU LB ι)) :
    SchemeHomOver t (gU LB ι) :=
  liftPt LB ι (LB.mul t (toB LB ι x) (toB LB ι y))
    (range_mul_subset_W LB ι t _ _ (range_toB_subset LB ι x) (range_toB_subset LB ι y))

def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) : SchemeHomOver t (gU LB ι) :=
  liftPt LB ι (LB.one t) (range_one_subset_W LB ι t)

def invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t (gU LB ι)) :
    SchemeHomOver t (gU LB ι) :=
  liftPt LB ι (LB.inv t (toB LB ι x)) (range_inv_subset_W LB ι t _ (range_toB_subset LB ι x))

theorem toB_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t (gU LB ι)) :
    toB LB ι (mulPt LB ι t x y) = LB.mul t (toB LB ι x) (toB LB ι y) :=
  toB_liftPt _ _ _ _

theorem toB_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    toB LB ι (onePt LB ι t) = LB.one t :=
  toB_liftPt _ _ _ _

theorem toB_invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t (gU LB ι)) : toB LB ι (invPt LB ι t x) = LB.inv t (toB LB ι x) :=
  toB_liftPt _ _ _ _

def openSubschemeGroupLaw : RelativeGroupLaw R (gU LB ι) where
  mul t x y := mulPt LB ι t x y
  one t := onePt LB ι t
  inv t x := invPt LB ι t x
  mul_assoc t x y z := by
    apply toB_injective LB ι
    simp only [toB_mulPt]
    exact LB.mul_assoc t _ _ _
  one_mul t x := by
    apply toB_injective LB ι
    simp only [toB_mulPt, toB_onePt]
    exact LB.one_mul t _
  mul_one t x := by
    apply toB_injective LB ι
    simp only [toB_mulPt, toB_onePt]
    exact LB.mul_one t _
  inv_mul_cancel t x := by
    apply toB_injective LB ι
    simp only [toB_mulPt, toB_invPt, toB_onePt]
    exact LB.inv_mul_cancel t _
  mul_natural t t' φ hφ x y := by
    apply toB_injective LB ι
    rw [toB_transition]
    simp only [toB_mulPt]
    rw [LB.mul_natural t t' φ hφ, toB_transition, toB_transition]

theorem hom_ιU {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (gU LB ι)) :
    NeronModelInfra.schemeHomOverComp ((openSubschemeGroupLaw LB ι).mul t x y)
        (⟨ιU LB ι, rfl⟩ : SchemeHomOver (gU LB ι) g) =
      LB.mul t (NeronModelInfra.schemeHomOverComp x (⟨ιU LB ι, rfl⟩ : SchemeHomOver (gU LB ι) g))
        (NeronModelInfra.schemeHomOverComp y (⟨ιU LB ι, rfl⟩ : SchemeHomOver (gU LB ι) g)) :=
  toB_mulPt LB ι t x y

theorem isCommutative_openSubschemeGroupLaw (hc : LB.IsCommutative) : (openSubschemeGroupLaw LB ι).IsCommutative := by
  intro T t x y
  apply toB_injective LB ι
  show toB LB ι (mulPt LB ι t x y) = toB LB ι (mulPt LB ι t y x)
  rw [toB_mulPt, toB_mulPt]
  exact hc t _ _

end Law

end ClosedFibreIdentityComponent
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion.ClosedFibreIdentityComponent"

open ClosedFibreIdentityComponent in
theorem solution
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [IsClosedImmersion ι] :
    ∃ (U : Scheme.{u}) (i : U ⟶ B) (LU : RelativeGroupLaw R (i ≫ g)),
      IsOpenImmersion i ∧
      Set.range i =
        (pullback.fst g ι ''
          (connectedComponent
            (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).1
              (IsLocalRing.closedPoint K)))ᶜ)ᶜ ∧
      pullback.fst g ι ⁻¹' Set.range i =
        connectedComponent
          (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).1 (IsLocalRing.closedPoint K)) ∧
      (Set.range (pullback.fst g ι))ᶜ ⊆ Set.range i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ g)),
        NeronModelInfra.schemeHomOverComp (LU.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g) =
          LB.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))) ∧
      (LB.IsCommutative → LU.IsCommutative) := by
  refine ⟨U LB ι, ιU LB ι, openSubschemeGroupLaw LB ι, inferInstance, range_ιU LB ι, ?_, ?_,
    fun t x y => hom_ιU LB ι t x y, isCommutative_openSubschemeGroupLaw LB ι⟩
  · rw [range_ιU]; exact preimage_W LB ι
  · rw [range_ιU]; exact compl_range_subset_W LB ι
end
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [IsClosedImmersion ι] :
    ∃ (U : Scheme.{u}) (i : U ⟶ B) (LU : RelativeGroupLaw R (i ≫ g)),
      IsOpenImmersion i ∧
      Set.range i =
        (pullback.fst g ι ''
          (connectedComponent
            (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).1
              (IsLocalRing.closedPoint K)))ᶜ)ᶜ ∧
      pullback.fst g ι ⁻¹' Set.range i =
        connectedComponent
          (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).1 (IsLocalRing.closedPoint K)) ∧
      (Set.range (pullback.fst g ι))ᶜ ⊆ Set.range i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ g)),
        NeronModelInfra.schemeHomOverComp (LU.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g) =
          LB.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))) ∧
      (LB.IsCommutative → LU.IsCommutative) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_isAdicComplete
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

namespace SolPiAlg

section Lift

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A)

lemma mem_pow_smul_top_iff (n : ℕ) (x : B) :
    x ∈ (I ^ n • ⊤ : Submodule A B) ↔ x ∈ (I.map (algebraMap A B)) ^ n := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow]
  rfl

lemma smodEq_iff (n : ℕ) (x y : B) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule A B)] ↔ x - y ∈ (I.map (algebraMap A B)) ^ n := by
  rw [SModEq.sub_mem, mem_pow_smul_top_iff]

def newton (x : B) : B := 3 * x ^ 2 - 2 * x ^ 3

lemma newton_sq_sub (x : B) :
    newton x ^ 2 - newton x = (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by
  unfold newton; ring

lemma newton_sub (x : B) : newton x - x = (x ^ 2 - x) * (1 - 2 * x) := by
  unfold newton; ring

def newtonSequence (x₀ : B) (n : ℕ) : B := newton^[n] x₀

lemma newtonSequence_zero (x₀ : B) : newtonSequence x₀ 0 = x₀ := rfl

lemma newtonSequence_succ (x₀ : B) (n : ℕ) : newtonSequence x₀ (n + 1) = newton (newtonSequence x₀ n) := by
  simp [newtonSequence, Function.iterate_succ_apply']

variable {I}

lemma newtonSequence_sq_sub_mem (x₀ : B) (h : x₀ ^ 2 - x₀ ∈ I.map (algebraMap A B)) (n : ℕ) :
    newtonSequence x₀ n ^ 2 - newtonSequence x₀ n ∈ (I.map (algebraMap A B)) ^ (n + 1) := by
  induction n with
  | zero => simpa [newtonSequence_zero] using h
  | succ n ih =>
    rw [newtonSequence_succ, newton_sq_sub]
    have : (newtonSequence x₀ n ^ 2 - newtonSequence x₀ n) ^ 2 ∈ (I.map (algebraMap A B)) ^ (n + 1 + 1) := by
      rw [pow_two, pow_succ _ (n + 1)]
      exact Ideal.mul_mem_mul ih (Ideal.pow_le_self (Nat.succ_ne_zero n) ih)
    exact Ideal.mul_mem_right _ _ this

lemma newtonSequence_succ_sub_mem (x₀ : B) (h : x₀ ^ 2 - x₀ ∈ I.map (algebraMap A B)) (n : ℕ) :
    newtonSequence x₀ (n + 1) - newtonSequence x₀ n ∈ (I.map (algebraMap A B)) ^ (n + 1) := by
  rw [newtonSequence_succ, newton_sub]
  exact Ideal.mul_mem_right _ _ (newtonSequence_sq_sub_mem x₀ h n)

lemma newtonSequence_sub_mem (x₀ : B) (h : x₀ ^ 2 - x₀ ∈ I.map (algebraMap A B)) {m n : ℕ} (hmn : m ≤ n) :
    newtonSequence x₀ n - newtonSequence x₀ m ∈ (I.map (algebraMap A B)) ^ m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 := newtonSequence_succ_sub_mem x₀ h n
    have h2 : newtonSequence x₀ (n + 1) - newtonSequence x₀ m
        = (newtonSequence x₀ (n + 1) - newtonSequence x₀ n) + (newtonSequence x₀ n - newtonSequence x₀ m) := by ring
    rw [h2]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by omega) h1) ih

variable (I)

theorem exists_isIdempotentElem_lift [IsAdicComplete I B] (x₀ : B)
    (h : x₀ ^ 2 - x₀ ∈ I.map (algebraMap A B)) :
    ∃ e : B, IsIdempotentElem e ∧ e - x₀ ∈ I.map (algebraMap A B) := by

  have hcauchy : ∀ {m n : ℕ}, m ≤ n → newtonSequence x₀ m ≡ newtonSequence x₀ n [SMOD (I ^ m • ⊤ : Submodule A B)] := by
    intro m n hmn
    rw [smodEq_iff, ← neg_sub]
    exact Submodule.neg_mem _ (newtonSequence_sub_mem x₀ h hmn)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (newtonSequence x₀) hcauchy
  refine ⟨L, ?_, ?_⟩
  ·
    have hzero : L ^ 2 - L = 0 := by
      refine IsHausdorff.haus' (I := I) (L ^ 2 - L) fun n => ?_
      rw [SModEq.zero, mem_pow_smul_top_iff]
      have h1 : newtonSequence x₀ n - L ∈ (I.map (algebraMap A B)) ^ n := (smodEq_iff I n _ _).mp (hL n)
      have h2 := Ideal.pow_le_pow_right (Nat.le_succ n) (newtonSequence_sq_sub_mem x₀ h n)
      have h3 : L ^ 2 - L = (newtonSequence x₀ n ^ 2 - newtonSequence x₀ n)
          - (newtonSequence x₀ n - L) * (newtonSequence x₀ n + L - 1) := by ring
      rw [h3]
      exact Ideal.sub_mem _ h2 (Ideal.mul_mem_right _ _ h1)
    show L * L = L
    rw [← sub_eq_zero, ← pow_two]; exact hzero
  · have h1 : newtonSequence x₀ 1 - L ∈ (I.map (algebraMap A B)) ^ 1 := (smodEq_iff I 1 _ _).mp (hL 1)
    have h2 : newtonSequence x₀ 1 - newtonSequence x₀ 0 ∈ (I.map (algebraMap A B)) ^ 1 := newtonSequence_succ_sub_mem x₀ h 0
    rw [pow_one] at h1 h2
    rw [newtonSequence_zero] at h2
    have : L - x₀ = (newtonSequence x₀ 1 - x₀) - (newtonSequence x₀ 1 - L) := by ring
    rw [this]
    exact Ideal.sub_mem _ h2 h1

end Lift

section HenselLocal

open IsLocalRing

lemma isArtinianRing_quotient (A : Type u) [CommRing A] [IsLocalRing A]
    (B : Type u) [CommRing B] [Algebra A B] [Module.Finite A B] :
    IsArtinianRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by

  letI : Algebra (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  haveI : IsScalarTower A (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    IsScalarTower.of_algebraMap_eq (fun a => rfl)
  haveI : Module.Finite A (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A _).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  exact IsArtinianRing.of_finite (A ⧸ maximalIdeal A) _

lemma map_maximalIdeal_le_of_isMaximal (A : Type u) [CommRing A] [IsLocalRing A]
    {B : Type u} [CommRing B] [Algebra A B] [Module.Finite A B] (M : Ideal B) [hM : M.IsMaximal] :
    (maximalIdeal A).map (algebraMap A B) ≤ M := by
  rw [Ideal.map_le_iff_le_comap]
  have hmax : (M.comap (algebraMap A B)).IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (S := B) M
  exact (IsLocalRing.eq_maximalIdeal hmax).ge

theorem isLocalRing_of_forall_isIdempotentElem (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (B : Type u) [CommRing B] [Algebra A B] [Module.Finite A B] [Nontrivial B]
    (h : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing B := by
  classical
  haveI : IsArtinianRing (B ⧸ ((maximalIdeal A).map (algebraMap A B))) :=
    isArtinianRing_quotient A B
  haveI : IsAdicComplete (maximalIdeal A) B :=
    IsAdicComplete.of_finite_of_isNoetherianRing (maximalIdeal A) B

  have huniq : ∀ M₁ M₂ : Ideal B, M₁.IsMaximal → M₂.IsMaximal → M₁ = M₂ := by
    intro M₁ M₂ h₁ h₂
    by_contra hne
    have hJ₁ : ((maximalIdeal A).map (algebraMap A B)) ≤ M₁ := map_maximalIdeal_le_of_isMaximal A M₁
    have hJ₂ : ((maximalIdeal A).map (algebraMap A B)) ≤ M₂ := map_maximalIdeal_le_of_isMaximal A M₂

    have hk : RingHom.ker (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) =
        (maximalIdeal A).map (algebraMap A B) := Ideal.mk_ker
    have hp₁ : (M₁.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)))).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (hk.symm ▸ hJ₁)
    have hp₂ : (M₂.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)))).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (hk.symm ▸ hJ₂)
    have hc₁ : (M₁.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)))).comap
        (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) = M₁ := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        hk, sup_eq_left.mpr hJ₁]
    have hc₂ : (M₂.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)))).comap
        (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) = M₂ := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        hk, sup_eq_left.mpr hJ₂]
    have hp : M₂.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) ≠
        M₁.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) :=
      fun heq => hne (by rw [← hc₁, ← hc₂, heq])
    haveI := hp₁.isPrime
    obtain ⟨r, hr₁, hr, hr'⟩ := IsArtinianRing.exists_not_mem_forall_mem_of_ne
      (M₁.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))))
    have hr₂ : r ∈ M₂.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) :=
      hr' _ hp₂.isPrime hp

    obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hx₀ : x₀ ^ 2 - x₀ ∈ ((maximalIdeal A).map (algebraMap A B)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero, pow_two]
      exact hr
    obtain ⟨e, he, hex⟩ := exists_isIdempotentElem_lift (maximalIdeal A) x₀ hx₀
    have hemk : Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)) e =
        Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)) x₀ := by
      rwa [Ideal.Quotient.eq]
    rcases h e he with rfl | rfl
    · rw [map_zero] at hemk
      exact hr₁ (hemk ▸ Ideal.zero_mem _)
    · rw [map_one] at hemk
      exact hp₂.ne_top ((Ideal.eq_top_iff_one _).mpr (hemk ▸ hr₂))
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  exact IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' => huniq M' M hM' hM⟩

theorem comap_eq_maximalIdeal_iff (A : Type u) [CommRing A] [IsLocalRing A]
    {B : Type u} [CommRing B] [Algebra A B] [Module.Finite A B] [IsLocalRing B]
    (p : Ideal B) [p.IsPrime] :
    p.comap (algebraMap A B) = maximalIdeal A ↔ p = maximalIdeal B := by
  constructor
  · intro hp
    haveI : (p.comap (algebraMap A B)).IsMaximal := hp ▸ inferInstance
    haveI : p.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap p this
    exact IsLocalRing.eq_maximalIdeal this
  · rintro rfl
    haveI : ((maximalIdeal B).comap (algebraMap A B)).IsMaximal :=
      CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    exact IsLocalRing.eq_maximalIdeal this

end HenselLocal

end SolPiAlg

namespace SolPiGeo

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Topology TopologicalSpace

section Idem

lemma isUnit_iff_not_isUnit_one_sub_of_isIdempotentElem {R : Type*} [CommRing R] [IsLocalRing R]
    {a : R} (ha : IsIdempotentElem a) : IsUnit a ↔ ¬ IsUnit (1 - a) := by
  constructor
  · intro hu hu'

    have h1 : a = 1 := by
      obtain ⟨u, rfl⟩ := hu
      have := ha.eq
      calc (u : R) = ↑u * ↑u * ↑u⁻¹ := by rw [Units.mul_inv_cancel_right]
        _ = ↑u * ↑u⁻¹ := by rw [this]
        _ = 1 := Units.mul_inv _
    rw [h1, sub_self] at hu'
    exact not_isUnit_zero hu'
  · intro h
    exact (IsLocalRing.isUnit_or_isUnit_one_sub_self a).resolve_right h

theorem isIdempotentElem_eq_zero_or_one {Q : Scheme.{u}} [CompactSpace Q] [PreconnectedSpace Q]
    (e : Γ(Q, ⊤)) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by

  have hcompl : ((Q.basicOpen e : Set Q))ᶜ = (Q.basicOpen (1 - e) : Set Q) := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Scheme.mem_basicOpen_top, map_sub, map_one]
    have hex : IsIdempotentElem (Q.presheaf.germ ⊤ x trivial e) := he.map _
    rw [isUnit_iff_not_isUnit_one_sub_of_isIdempotentElem hex, not_not]
  have hclopen : IsClopen (Q.basicOpen e : Set Q) := by
    refine ⟨?_, (Q.basicOpen e).isOpen⟩
    rw [← isOpen_compl_iff, hcompl]
    exact (Q.basicOpen (1 - e)).isOpen
  rcases isClopen_iff.mp hclopen with h | h
  ·
    left
    have hbot : Q.basicOpen e = ⊥ := by
      apply TopologicalSpace.Opens.ext; simpa using h
    obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot e).mpr hbot
    calc e = e ^ (n + 1) := (he.pow_succ_eq n).symm
      _ = 0 := by rw [pow_succ, hn, zero_mul]
  ·
    right
    have hbot : Q.basicOpen (1 - e) = ⊥ := by
      apply TopologicalSpace.Opens.ext
      simp only [TopologicalSpace.Opens.coe_bot]
      rw [← hcompl, h, Set.compl_univ]
    obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot (1 - e)).mpr hbot
    have h1 : (1 - e) = 0 := by
      calc (1 - e) = (1 - e) ^ (n + 1) := (he.one_sub.pow_succ_eq n).symm
        _ = 0 := by rw [pow_succ, hn, zero_mul]
    exact (sub_eq_zero.mp h1).symm

end Idem

section Conn

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A]

lemma apply_eq_comap_toSpecΓ {Q : Scheme.{u}} (g : Q ⟶ Spec (CommRingCat.of A)) (y : Q) :
    g y = PrimeSpectrum.comap (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
      (Q.toSpecΓ y) := by
  have hnat := Scheme.toSpecΓ_naturality g
  rw [← SpecMap_ΓSpecIso_hom] at hnat
  have h1 : (Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom) (g y)
      = (Spec.map g.appTop) (Q.toSpecΓ y) := by
    have := congrArg (fun h : Q ⟶ _ => h y) hnat
    simpa only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] using this
  rw [Spec.map_apply, Spec.map_apply] at h1
  have h2 := congrArg (PrimeSpectrum.comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) h1
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply] at h2
  have h3 : ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) = RingHom.id A := by
    rw [← CommRingCat.hom_comp, CategoryTheory.Iso.inv_hom_id, CommRingCat.hom_id]
  rw [h3, PrimeSpectrum.comap_id] at h2
  exact h2

theorem isPreconnected_fibre_of_connectedSpace {Q : Scheme.{u}} (g : Q ⟶ Spec (CommRingCat.of A))
    [IsProper g] [ConnectedSpace Q] : _root_.IsPreconnected (g ⁻¹' {closedPoint A}) := by
  haveI : CompactSpace Q := QuasiCompact.compactSpace_of_compactSpace g

  let φ : A →+* Γ(Q, ⊤) := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  letI : Algebra A Γ(Q, ⊤) := φ.toAlgebra
  haveI : Module.Finite A Γ(Q, ⊤) := by
    have hF : g.appTop.hom.Finite :=
      AlgebraicGeometry.finite_appTop_of_isProper_of_isNoetherianRing g
    have : φ.Finite := RingHom.Finite.comp hF (RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.surjective)
    exact this
  haveI : Nonempty (⊤ : Q.Opens) := ⟨⟨Classical.arbitrary Q, trivial⟩⟩
  haveI : Nontrivial Γ(Q, ⊤) := inferInstance
  haveI : IsLocalRing Γ(Q, ⊤) := SolPiAlg.isLocalRing_of_forall_isIdempotentElem A Γ(Q, ⊤)
    (fun e he => isIdempotentElem_eq_zero_or_one e he)
  haveI : IsNoetherianRing Γ(Q, ⊤) := IsNoetherianRing.of_finite A Γ(Q, ⊤)

  haveI : IsProper (Q.toSpecΓ ≫ Spec.map g.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]; infer_instance
  haveI : IsProper Q.toSpecΓ := IsProper.of_comp _ (Spec.map g.appTop)
  have hbij : Function.Bijective Q.toSpecΓ.appTop := by
    rw [Scheme.toSpecΓ_appTop]; exact ConcreteCategory.bijective_of_isIso _

  have key : _root_.IsPreconnected (Q.toSpecΓ ⁻¹' {closedPoint Γ(Q, ⊤)}) :=
    AlgebraicGeometry.isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop
      (A := Γ(Q, ⊤)) Q.toSpecΓ hbij

  suffices exists_place_above₆ : g ⁻¹' {closedPoint A} = Q.toSpecΓ ⁻¹' {closedPoint Γ(Q, ⊤)} by
    rwa [exists_place_above₆]
  ext y
  simp only [Set.mem_preimage]
  rw [apply_eq_comap_toSpecΓ g y]
  constructor
  · intro h
    have h' : (Q.toSpecΓ y).asIdeal.comap (algebraMap A Γ(Q, ⊤)) = maximalIdeal A :=
      congrArg PrimeSpectrum.asIdeal h
    exact PrimeSpectrum.ext ((SolPiAlg.comap_eq_maximalIdeal_iff A _).mp h')
  · intro h
    rw [h]
    exact PrimeSpectrum.ext ((SolPiAlg.comap_eq_maximalIdeal_iff A _).mpr rfl)

end Conn

section Components

theorem isOpen_connectedComponent' {X : Type*} [TopologicalSpace X] [NoetherianSpace X] (x : X) :
    IsOpen (connectedComponent x) := by
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  have hcompl : (connectedComponent x)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents X | Disjoint Z (connectedComponent x)}, Z := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
        mem_irreducibleComponent⟩
      rw [Set.disjoint_left]
      intro z hz hzx
      have h1 : irreducibleComponent y ⊆ connectedComponent z :=
        isIrreducible_irreducibleComponent.isConnected.subset_connectedComponent hz
      have h2 : connectedComponent x = connectedComponent z := connectedComponent_eq hzx
      exact hy (h2 ▸ h1 mem_irreducibleComponent)
    · rintro ⟨Z, ⟨-, hdisj⟩, hyZ⟩ hy
      exact Set.disjoint_left.mp hdisj hyZ hy
  rw [← isClosed_compl_iff, hcompl]
  exact (hfin.subset (Set.sep_subset _ _)).isClosed_biUnion
    fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

end Components

section ClosedPointOfField

variable {R : Type u} [CommRing R] [IsLocalRing R] {K : Type u} [Field K]
  (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion ι]

lemma surjective_preimage : Function.Surjective (Spec.preimage ι).hom := by
  have h : Function.Surjective (ι.appTop) := ι.app_surjective ⊤ (isAffineOpen_top _)
  have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage ι)
  rw [Spec.map_preimage] at hnat
  have heq : (Spec.preimage ι) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ι.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    rw [hnat, CategoryTheory.Iso.inv_hom_id_assoc]
  have hsurj : Function.Surjective
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ι.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom := by
    simp only [CommRingCat.hom_comp, RingHom.coe_comp]
    exact ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.surjective.comp h).comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.surjective
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, by rw [heq]; exact hx⟩

lemma apply_eq_closedPoint (z : Spec (CommRingCat.of K)) : ι z = closedPoint R := by
  have hι : ι = Spec.map (Spec.preimage ι) := (Spec.map_preimage ι).symm
  rw [hι]
  apply PrimeSpectrum.ext
  change Ideal.comap (Spec.preimage ι).hom z.asIdeal = maximalIdeal R
  have hz : z.asIdeal = ⊥ := (Ideal.eq_bot_or_top z.asIdeal).resolve_right z.isPrime.ne_top
  rw [hz, ← RingHom.ker_eq_comap_bot]
  exact IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective _ (surjective_preimage ι))

lemma range_eq : Set.range ι = {closedPoint R} := by
  ext p
  simp only [Set.mem_range]
  exact ⟨fun ⟨z, hz⟩ => hz ▸ apply_eq_closedPoint ι z, fun h => ⟨closedPoint K, h ▸ apply_eq_closedPoint ι _⟩⟩

end ClosedPointOfField

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A]
  {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
  [IsClosedImmersion ι]

lemma isPreconnected_preimage_connectedComponent (x : P) :
    _root_.IsPreconnected (pullback.fst q ι ⁻¹' connectedComponent x) := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  haveI : IsNoetherian P := {}

  let U : P.Opens := ⟨connectedComponent x, isOpen_connectedComponent' x⟩
  haveI : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  haveI : ConnectedSpace (U : Scheme.{u}) := ‹ConnectedSpace U›
  haveI : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [Scheme.Opens.range_ι]; exact isClosed_connectedComponent)
  have h1 : _root_.IsPreconnected ((U.ι ≫ q) ⁻¹' {closedPoint A}) :=
    isPreconnected_fibre_of_connectedSpace (U.ι ≫ q)
  have h2 : _root_.IsPreconnected (U.ι '' ((U.ι ≫ q) ⁻¹' {closedPoint A})) :=
    h1.image _ U.ι.continuous.continuousOn
  have h3 : U.ι '' ((U.ι ≫ q) ⁻¹' {closedPoint A}) = connectedComponent x ∩ q ⁻¹' {closedPoint A} := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Scheme.Hom.comp_base,
      TopCat.coe_comp, Function.comp_apply, Set.mem_inter_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by simp [Scheme.Opens.ι_apply], hz⟩
    · rintro ⟨hy, hqy⟩
      exact ⟨⟨y, hy⟩, by simpa [Scheme.Opens.ι_apply] using hqy, rfl⟩
  rw [h3] at h2

  have hrange : Set.range (pullback.fst q ι) = q ⁻¹' {closedPoint A} := by
    rw [Scheme.Pullback.range_fst, range_eq ι]
  have h4 : pullback.fst q ι ⁻¹' connectedComponent x
      = pullback.fst q ι ⁻¹' (connectedComponent x ∩ q ⁻¹' {closedPoint A}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_inter_iff, iff_self_and]
    intro _
    have : pullback.fst q ι w ∈ Set.range (pullback.fst q ι) := ⟨w, rfl⟩
    rw [hrange] at this
    exact this
  rw [h4]
  refine ((pullback.fst q ι).isEmbedding.isInducing.isPreconnected_image).mp ?_
  rwa [Set.image_preimage_eq_of_subset]
  rw [hrange]
  exact Set.inter_subset_right

theorem main (V₀ : Set ↥(pullback q ι)) (hV₀ : IsClopen V₀) :
    ∃ V : Set P, IsClopen V ∧ pullback.fst q ι ⁻¹' V = V₀ := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace q
  haveI : IsNoetherian P := {}
  let f := pullback.fst q ι
  refine ⟨⋃ z ∈ V₀, connectedComponent (f z), ⟨?_, ?_⟩, ?_⟩
  ·
    rw [← isOpen_compl_iff]
    have : (⋃ z ∈ V₀, connectedComponent (f z))ᶜ =
        ⋃ y ∈ (⋃ z ∈ V₀, connectedComponent (f z))ᶜ, connectedComponent y := by
      apply subset_antisymm
      · intro y hy
        exact Set.mem_biUnion hy mem_connectedComponent
      · intro w hw
        simp only [Set.mem_iUnion, Set.mem_compl_iff, exists_prop, not_exists, not_and] at hw ⊢
        obtain ⟨y, hy, hwy⟩ := hw
        intro z hz hwz
        have e1 : connectedComponent (f z) = connectedComponent w := connectedComponent_eq hwz
        have e2 : connectedComponent y = connectedComponent w := connectedComponent_eq hwy
        exact hy z hz (by rw [e1, ← e2]; exact mem_connectedComponent)
    rw [this]
    exact isOpen_biUnion fun y _ => isOpen_connectedComponent' y
  · exact isOpen_biUnion fun z _ => isOpen_connectedComponent' (f z)
  · apply subset_antisymm
    · intro w hw
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop] at hw
      obtain ⟨z, hz, hwz⟩ := hw
      have hpc := isPreconnected_preimage_connectedComponent q ι (f z)
      have hsub : f ⁻¹' connectedComponent (f z) ⊆ V₀ :=
        hpc.subset_isClopen hV₀ ⟨z, mem_connectedComponent, hz⟩
      exact hsub hwz
    · intro z hz
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      exact ⟨z, hz, mem_connectedComponent⟩

end Main

end SolPiGeo

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    [IsClosedImmersion ι]
    (V₀ : Set ↥(pullback q ι)) (hV₀ : IsClopen V₀) :
    ∃ V : Set P, IsClopen V ∧ pullback.fst q ι ⁻¹' V = V₀ :=
  SolPiGeo.main q ι V₀ hV₀
end S_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_isAdicComplete
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isClopen_preimage_eq_of_isProper_of_isAdicComplete
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    [IsClosedImmersion ι]
    (V₀ : Set ↥(pullback q ι)) (hV₀ : IsClopen V₀) :
    ∃ V : Set P, IsClopen V ∧ pullback.fst q ι ⁻¹' V = V₀ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_isAdicComplete.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_opens_isClosed_isProper_of_isProper_pullback_snd_of_isAdicComplete
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u

namespace ProperClopenNbhd

section ClosedPointOfField

variable {R : Type u} [CommRing R] [IsLocalRing R] {K : Type u} [Field K]
  (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion ι]

lemma surjective_preimage : Function.Surjective (Spec.preimage ι).hom := by
  have h : Function.Surjective (ι.appTop) := ι.app_surjective ⊤ (isAffineOpen_top _)
  have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage ι)
  rw [Spec.map_preimage] at hnat
  have heq : (Spec.preimage ι) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ι.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    rw [hnat, Iso.inv_hom_id_assoc]
  have hsurj : Function.Surjective
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ι.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom := by
    simp only [CommRingCat.hom_comp, RingHom.coe_comp]
    exact ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.surjective.comp h).comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.surjective
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, by rw [heq]; exact hx⟩

lemma apply_eq_closedPoint (z : Spec (CommRingCat.of K)) : ι z = closedPoint R := by
  have hι : ι = Spec.map (Spec.preimage ι) := (Spec.map_preimage ι).symm
  rw [hι]
  apply PrimeSpectrum.ext
  change Ideal.comap (Spec.preimage ι).hom z.asIdeal = maximalIdeal R
  have hz : z.asIdeal = ⊥ := (Ideal.eq_bot_or_top z.asIdeal).resolve_right z.isPrime.ne_top
  rw [hz, ← RingHom.ker_eq_comap_bot]
  exact IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective _ (surjective_preimage ι))

lemma closedPoint_mem_range : closedPoint R ∈ Set.range ι :=
  ⟨closedPoint K, apply_eq_closedPoint ι _⟩

lemma exists_mem_of_isClosed {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of R))
    [UniversallyClosed q] {C : Set P} (hC : IsClosed C) {w : P} (hw : w ∈ C) :
    ∃ w' ∈ C, q w' ∈ Set.range ι := by
  have hcl : IsClosed (q '' closure {w}) := q.isClosedMap _ isClosed_closure
  have hmem : closedPoint R ∈ q '' closure {w} := by
    have hspec : q w ⤳ closedPoint R := IsLocalRing.specializes_closedPoint (q w)
    exact hspec.mem_closed hcl ⟨w, subset_closure rfl, rfl⟩
  obtain ⟨w', hw', hqw'⟩ := hmem
  exact ⟨w', (hC.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hw)) hw',
    hqw' ▸ closedPoint_mem_range ι⟩

end ClosedPointOfField

section Main

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
  [IsClosedImmersion ι] [IsProper (pullback.snd f ι)]

  {X' P : Scheme.{u}} (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A))
  [IsProper π] [Surjective π] [IsOpenImmersion j] [IsProper q] (hcomm : j ≫ q = π ≫ f)

noncomputable abbrev pP := pullback.fst q ι

noncomputable abbrev j₀ := pullback.snd j (pP ι q)

include hcomm in

lemma isProper_j₀_comp : IsProper (j₀ ι j q ≫ pullback.snd q ι) := by

  have h1 : IsProper (pullback.snd (π ≫ f) ι) := by
    have : IsProper ((pullbackRightPullbackFstIso f ι π).hom ≫ pullback.snd (π ≫ f) ι) := by
      rw [pullbackRightPullbackFstIso_hom_snd]; infer_instance
    exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).mp this

  have h2 : IsProper (pullback.snd (j ≫ q) ι) := by
    have : (pullback.congrHom hcomm rfl).hom ≫ pullback.snd (π ≫ f) ι = pullback.snd (j ≫ q) ι := by
      rw [pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
    rw [← this]; infer_instance
  have h3 : j₀ ι j q ≫ pullback.snd q ι =
      (pullbackRightPullbackFstIso q ι j).hom ≫ pullback.snd (j ≫ q) ι := by
    rw [pullbackRightPullbackFstIso_hom_snd]
  rw [h3]; infer_instance

include hcomm in
lemma isProper_j₀ : IsProper (j₀ ι j q) :=
  haveI := isProper_j₀_comp f ι π j q hcomm
  IsProper.of_comp (j₀ ι j q) (pullback.snd q ι)

lemma isClopen_range_j₀ (hp : IsProper (j₀ ι j q)) : IsClopen (Set.range (j₀ ι j q)) := by
  refine ⟨?_, ?_⟩
  · haveI := hp; exact (j₀ ι j q).isClosedMap.isClosed_range
  · rw [Scheme.Pullback.range_snd]
    exact (IsOpenImmersion.isOpen_range j).preimage (pP ι q).continuous

variable (V : Set P) (hV : IsClopen V) (hVfib : pP ι q ⁻¹' V = Set.range (j₀ ι j q))
include f ι π j q hcomm V hV hVfib

lemma subset_range_j : V ⊆ Set.range j := by
  intro v hv
  by_contra hvj
  have hW : IsClosed (V ∩ (Set.range j)ᶜ) :=
    hV.1.inter (IsOpenImmersion.isOpen_range j).isClosed_compl
  obtain ⟨w', ⟨hw'V, hw'j⟩, hqw'⟩ := exists_mem_of_isClosed ι q hW ⟨hv, hvj⟩

  have hw'range : w' ∈ Set.range (pP ι q) := by
    rw [Scheme.Pullback.range_fst]; exact hqw'
  obtain ⟨y, rfl⟩ := hw'range
  have hy : y ∈ pP ι q ⁻¹' V := hw'V
  rw [hVfib, Scheme.Pullback.range_snd] at hy
  exact hw'j hy

def Zop : X'.Opens := ⟨j ⁻¹' V, hV.2.preimage j.continuous⟩

lemma isClosed_Zop : IsClosed (Zop j V hV : Set X') := hV.1.preimage j.continuous

lemma image_Zop : j '' (Zop j V hV : Set X') = V :=
  Set.image_preimage_eq_of_subset (subset_range_j f ι π j q hcomm V hV hVfib)

lemma isProper_Zop : IsProper ((Zop j V hV).ι ≫ j ≫ q) := by
  have hrange : Set.range ((Zop j V hV).ι ≫ j) = V := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    exact image_Zop f ι π j q hcomm V hV hVfib
  haveI : IsClosedImmersion ((Zop j V hV).ι ≫ j) :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [hrange]; exact hV.1)
  rw [← Category.assoc]; infer_instance

lemma mem_Zop_of {z : X'} (hz : (π ≫ f) z ∈ Set.range ι) : z ∈ (Zop j V hV : Set X') := by
  change j z ∈ V
  have hjz : j z ∈ Set.range (pP ι q) := by
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, ← Scheme.Hom.comp_apply, hcomm]; exact hz
  obtain ⟨y, hy⟩ := hjz
  have : y ∈ pP ι q ⁻¹' V := by
    rw [hVfib, Scheme.Pullback.range_snd]; exact ⟨z, hy.symm⟩
  rw [← hy]; exact this

lemma isClosed_image_j {C : Set X'} (hC : IsClosed C) (hCZ : C ⊆ (Zop j V hV : Set X')) :
    IsClosed (j '' C) := by
  have heq : j '' C = V ∩ (j '' Cᶜ)ᶜ := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hCZ hz, ?_⟩
      rintro ⟨z', hz', hzz'⟩
      exact hz' (j.isOpenEmbedding.injective hzz' ▸ hz)
    · rintro ⟨hcV, hc⟩
      obtain ⟨z, rfl⟩ := subset_range_j f ι π j q hcomm V hV hVfib hcV
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      exact hc ⟨z, hz, rfl⟩
  rw [heq]
  exact hV.1.inter (j.isOpenEmbedding.isOpenMap _ hC.isOpen_compl).isClosed_compl

lemma disjoint_images :
    Disjoint (π '' (Zop j V hV : Set X')) (π '' (Zop j V hV : Set X')ᶜ) := by
  rw [Set.disjoint_left]
  rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hx⟩

  have hC1Z : closure {z₁} ⊆ (Zop j V hV : Set X') :=
    (isClosed_Zop f ι π j q hcomm V hV hVfib).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz₁)
  have hcl : IsClosed (j '' closure {z₁}) := isClosed_image_j f ι π j q hcomm V hV hVfib isClosed_closure hC1Z
  obtain ⟨w, ⟨z₁', hz₁', rfl⟩, hqw⟩ :=
    exists_mem_of_isClosed ι q hcl ⟨z₁, subset_closure rfl, rfl⟩

  have hc : π z₁' ∈ closure {π z₁} := by
    rw [← Set.image_singleton]
    exact image_closure_subset_closure_image π.continuous ⟨z₁', hz₁', rfl⟩
  have hcs : f (π z₁') ∈ Set.range ι := by
    rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]; exact hqw

  have hsub : closure {π z₁} ⊆ π '' closure {z₂} :=
    (π.isClosedMap _ isClosed_closure).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨z₂, subset_closure rfl, hx⟩)
  obtain ⟨z₂', hz₂', hzz⟩ := hsub hc

  have hz₂'Z : z₂' ∉ (Zop j V hV : Set X') := by
    have : closure {z₂} ⊆ (Zop j V hV : Set X')ᶜ :=
      (Zop j V hV).isOpen.isClosed_compl.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hz₂)
    exact this hz₂'
  apply hz₂'Z
  apply mem_Zop_of f ι π j q hcomm V hV hVfib
  rw [Scheme.Hom.comp_apply, hzz]; exact hcs

def Uop : X.Opens :=
  ⟨(π '' (Zop j V hV : Set X')ᶜ)ᶜ,
    (π.isClosedMap _ (Zop j V hV).isOpen.isClosed_compl).isOpen_compl⟩

lemma coe_Uop_eq : (Uop π j V hV : Set X) = π '' (Zop j V hV : Set X') := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := π.surjective x
    by_cases hz : z ∈ (Zop j V hV : Set X')
    · exact ⟨z, hz, rfl⟩
    · exact absurd ⟨z, hz, rfl⟩ hx
  · intro hx hx'
    exact Set.disjoint_left.mp (disjoint_images f ι π j q hcomm V hV hVfib) hx hx'

lemma isClosed_Uop : IsClosed (Uop π j V hV : Set X) := by
  rw [coe_Uop_eq f ι π j q hcomm V hV hVfib]
  exact π.isClosedMap _ (isClosed_Zop f ι π j q hcomm V hV hVfib)

lemma range_fst_subset_Uop : Set.range (pullback.fst f ι) ⊆ (Uop π j V hV : Set X) := by
  rintro x hx ⟨z, hz, rfl⟩
  rw [Scheme.Pullback.range_fst] at hx
  exact hz (mem_Zop_of f ι π j q hcomm V hV hVfib (by rw [Scheme.Hom.comp_apply]; exact hx))

noncomputable def πU : (Zop j V hV).toScheme ⟶ (Uop π j V hV).toScheme :=
  IsOpenImmersion.lift (Uop π j V hV).ι ((Zop j V hV).ι ≫ π) (by
    rw [Scheme.Opens.range_ι, coe_Uop_eq f ι π j q hcomm V hV hVfib, Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι])

lemma πU_fac : πU f ι π j q hcomm V hV hVfib ≫ (Uop π j V hV).ι = (Zop j V hV).ι ≫ π :=
  IsOpenImmersion.lift_fac _ _ _

lemma surjective_πU : Surjective (πU f ι π j q hcomm V hV hVfib) := by
  refine ⟨fun u => ?_⟩
  have hu : (Uop π j V hV).ι u ∈ (Uop π j V hV : Set X) := by
    rw [← Scheme.Opens.range_ι]; exact ⟨u, rfl⟩
  rw [coe_Uop_eq f ι π j q hcomm V hV hVfib] at hu
  obtain ⟨z, hz, hzu⟩ := hu
  obtain ⟨w, rfl⟩ : z ∈ Set.range (Zop j V hV).ι := by rw [Scheme.Opens.range_ι]; exact hz
  refine ⟨w, (Uop π j V hV).ι.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, πU_fac f ι π j q hcomm V hV hVfib, Scheme.Hom.comp_apply, hzu]

lemma isProper_Uop : IsProper ((Uop π j V hV).ι ≫ f) := by
  have h1 : IsProper (πU f ι π j q hcomm V hV hVfib ≫ (Uop π j V hV).ι ≫ f) := by
    rw [← Category.assoc, πU_fac f ι π j q hcomm V hV hVfib, Category.assoc, ← hcomm]
    exact isProper_Zop f ι π j q hcomm V hV hVfib
  haveI := surjective_πU f ι π j q hcomm V hV hVfib
  have h2 : UniversallyClosed ((Uop π j V hV).ι ≫ f) :=
    UniversallyClosed.of_comp_surjective (πU f ι π j q hcomm V hV hVfib) _
  exact ⟨⟩

end Main

end ProperClopenNbhd

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    [IsClosedImmersion ι] [IsProper (pullback.snd f ι)] :
    ∃ U : X.Opens, IsClosed (U : Set X) ∧ IsProper (U.ι ≫ f) ∧
      Set.range (pullback.fst f ι) ⊆ (U : Set X) := by
  obtain ⟨X', P, π, j, q, hπ, hπs, hj, hq, hcomm⟩ :=
    AlgebraicGeometry.exists_isProper_surjective_isOpenImmersion_comp_eq_of_isSeparated f
  have hp := ProperClopenNbhd.isProper_j₀ f ι π j q hcomm
  obtain ⟨V, hV, hVfib⟩ :=
    AlgebraicGeometry.exists_isClopen_preimage_eq_of_isProper_of_isAdicComplete q ι
      (Set.range (ProperClopenNbhd.j₀ ι j q)) (ProperClopenNbhd.isClopen_range_j₀ ι j q hp)
  exact ⟨ProperClopenNbhd.Uop π j V hV, ProperClopenNbhd.isClosed_Uop f ι π j q hcomm V hV hVfib,
    ProperClopenNbhd.isProper_Uop f ι π j q hcomm V hV hVfib,
    ProperClopenNbhd.range_fst_subset_Uop f ι π j q hcomm V hV hVfib⟩
end S_AlgebraicGeometry_exists_opens_isClosed_isProper_of_isProper_pullback_snd_of_isAdicComplete
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_opens_isClosed_isProper_of_isProper_pullback_snd_of_isAdicComplete
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    [IsClosedImmersion ι] [IsProper (pullback.snd f ι)] :
    ∃ U : X.Opens, IsClosed (U : Set X) ∧ IsProper (U.ι ≫ f) ∧
      Set.range (pullback.fst f ι) ⊆ (U : Set X) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_opens_isClosed_isProper_of_isProper_pullback_snd_of_isAdicComplete.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u

namespace IsProperOfProperClosedFibre

section ClosedPointOfField

variable {R : Type u} [CommRing R] {K : Type u} [Field K]
  (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion ι]

noncomputable def ringHomOf : R →+* K := (Spec.preimage ι).hom

lemma specMap_ringHomOf : Spec.map (CommRingCat.ofHom (ringHomOf ι)) = ι := by
  simp [ringHomOf]

lemma surjective_ringHomOf : Function.Surjective (ringHomOf ι) := by
  have h : Function.Surjective (ι.appTop) := ι.app_surjective ⊤ (isAffineOpen_top _)
  have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage ι)
  rw [Spec.map_preimage] at hnat

  have heq : (Spec.preimage ι) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ι.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    rw [hnat, Iso.inv_hom_id_assoc]
  have hsurj : Function.Surjective
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ι.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom := by
    simp only [CommRingCat.hom_comp, RingHom.coe_comp]
    exact ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.surjective.comp h).comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.surjective
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨x, ?_⟩
  change (Spec.preimage ι).hom x = y
  rw [heq]; exact hx

lemma ker_ringHomOf_isMaximal : (RingHom.ker (ringHomOf ι)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (surjective_ringHomOf ι)

lemma ker_ringHomOf_eq [IsLocalRing R] : RingHom.ker (ringHomOf ι) = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (ker_ringHomOf_isMaximal ι)

end ClosedPointOfField

section Completion

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

abbrev CompletedBase : Type u := AdicCompletion (maximalIdeal R) R

scoped instance : IsNoetherianRing (CompletedBase R) := AdicCompletion.isNoetherianRing_of_isNoetherianRing _

scoped instance : IsAdicComplete (maximalIdeal (CompletedBase R)) (CompletedBase R) := by
  rw [AdicCompletion.maximalIdeal_eq_map]
  exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) (CompletedBase R)).mpr
    (AdicCompletion.isAdicComplete AdicCompletion.maximalIdeal_fg)

scoped instance : IsLocalHom (algebraMap R (CompletedBase R)) :=
  ⟨fun _ h => AdicCompletion.isUnit_of_isUnit_algebraMap h⟩

scoped instance : Module.FaithfullyFlat R (CompletedBase R) := Module.FaithfullyFlat.of_flat_of_isLocalHom

noncomputable abbrev cmap : Spec (CommRingCat.of (CompletedBase R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (CompletedBase R)))

lemma flat_and_surjective_completionMap : Flat (cmap R) ∧ Surjective (cmap R) := by
  rw [flat_and_surjective_SpecMap_iff]
  change (algebraMap R (CompletedBase R)).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  infer_instance

scoped instance : Flat (cmap R) := (flat_and_surjective_completionMap R).1
scoped instance : Surjective (cmap R) := (flat_and_surjective_completionMap R).2

variable {R}
variable {K : Type u} [Field K]
  (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion ι]

noncomputable def ghat : CompletedBase R →+* K :=
  (Ideal.Quotient.lift (maximalIdeal R ^ 1) (ringHomOf ι) (fun a ha => by
      rw [pow_one, ← ker_ringHomOf_eq ι] at ha; exact ha)).comp
    (AdicCompletion.evalₐ (maximalIdeal R) 1).toRingHom

lemma completedRingHom_comp_algebraMap : (ghat ι).comp (algebraMap R (CompletedBase R)) = ringHomOf ι := by
  ext a
  simp only [ghat, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AdicCompletion.evalₐ_algebraMap, Ideal.Quotient.lift_mk]

lemma surjective_completedRingHom : Function.Surjective (ghat ι) := by
  intro y
  obtain ⟨a, rfl⟩ := surjective_ringHomOf ι y
  exact ⟨algebraMap R (CompletedBase R) a, by rw [← completedRingHom_comp_algebraMap ι]; rfl⟩

noncomputable abbrev ιhat : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (CompletedBase R)) :=
  Spec.map (CommRingCat.ofHom (ghat ι))

scoped instance : IsClosedImmersion (ιhat ι) :=
  IsClosedImmersion.spec_of_surjective _ (surjective_completedRingHom ι)

lemma completedPoint_comp_completionMap : ιhat ι ≫ cmap R = ι := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, completedRingHom_comp_algebraMap, specMap_ringHomOf]

lemma ιhat_apply (z : Spec (CommRingCat.of K)) :
    (ιhat ι) z = closedPoint (CompletedBase R) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (ghat ι) z.asIdeal = maximalIdeal (CompletedBase R)
  have hz : z.asIdeal = ⊥ := by
    haveI := z.isPrime
    exact (Ideal.eq_bot_or_top z.asIdeal).resolve_right z.isPrime.ne_top
  rw [hz, ← RingHom.ker_eq_comap_bot]
  exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (surjective_completedRingHom ι))

lemma closedPoint_mem_range_ιhat : closedPoint (CompletedBase R) ∈ Set.range (ιhat ι) :=
  ⟨closedPoint K, ιhat_apply ι _⟩

end Completion

section Main

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyConnected f]
  (e : Spec (CommRingCat.of R) ⟶ X) (he : e ≫ f = 𝟙 (Spec (CommRingCat.of R)))
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  [IsClosedImmersion ι] [IsProper (pullback.snd f ι)]

noncomputable abbrev completedBaseChange₂ : pullback f (cmap R) ⟶ Spec (CommRingCat.of (CompletedBase R)) :=
  pullback.snd f (cmap R)

noncomputable def completedUnitSection : Spec (CommRingCat.of (CompletedBase R)) ⟶ pullback f (cmap R) :=
  pullback.lift (cmap R ≫ e) (𝟙 _) (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])

@[scoped simp] lemma completedUnitSection_comp_completedHom : completedUnitSection f e he ≫ completedBaseChange₂ f = 𝟙 _ := pullback.lift_snd _ _ _

scoped instance isProper_fibre_hat : IsProper (pullback.snd (completedBaseChange₂ f) (ιhat ι)) := by
  let i₁ : pullback (completedBaseChange₂ f) (ιhat ι) ≅ pullback f (ιhat ι ≫ cmap R) :=
    pullbackLeftPullbackSndIso f (cmap R) (ιhat ι)
  let i₂ : pullback f (ιhat ι ≫ cmap R) ≅ pullback f ι :=
    pullback.congrHom rfl (completedPoint_comp_completionMap ι)
  have h : (i₁ ≪≫ i₂).hom ≫ pullback.snd f ι = pullback.snd (completedBaseChange₂ f) (ιhat ι) := by
    rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_snd,
      Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]
  rw [← h]
  infer_instance

include e he ι in

lemma isProper_completedHom : IsProper (completedBaseChange₂ f) := by
  obtain ⟨U, hUcl, hUprop, hUfib⟩ :=
    AlgebraicGeometry.exists_opens_isClosed_isProper_of_isProper_pullback_snd_of_isAdicComplete
      (completedBaseChange₂ f) (ιhat ι)

  have hsec : ∀ y, completedUnitSection f e he y ∈ (U : Set _) := by
    have hcp : completedUnitSection f e he (closedPoint (CompletedBase R)) ∈ (U : Set _) := by
      apply hUfib
      rw [Scheme.Pullback.range_fst]
      change completedBaseChange₂ f (completedUnitSection f e he (closedPoint (CompletedBase R))) ∈ Set.range (ιhat ι)
      rw [← Scheme.Hom.comp_apply, completedUnitSection_comp_completedHom]
      exact closedPoint_mem_range_ιhat ι
    intro y
    have hy : y ⤳ closedPoint (CompletedBase R) := IsLocalRing.specializes_closedPoint y
    exact (hy.map (completedUnitSection f e he).continuous).mem_open U.isOpen hcp

  have hU : U = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hconn := (completedBaseChange₂ f).isConnected_preimage_singleton (completedBaseChange₂ f x)
    have hsub : (completedBaseChange₂ f) ⁻¹' {completedBaseChange₂ f x} ⊆ (U : Set _) :=
      hconn.isPreconnected.subset_isClopen ⟨hUcl, U.isOpen⟩
        ⟨completedUnitSection f e he (completedBaseChange₂ f x), by
          change completedBaseChange₂ f (completedUnitSection f e he _) = _
          rw [← Scheme.Hom.comp_apply, completedUnitSection_comp_completedHom]; rfl, hsec _⟩
    exact hsub rfl
  subst hU
  have h2 : (pullback f (cmap R)).topIso.hom ≫ completedBaseChange₂ f = (⊤ : (pullback f (cmap R)).Opens).ι ≫ completedBaseChange₂ f := by
    rw [Scheme.topIso_hom]
  rw [← h2] at hUprop
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).mp hUprop

include e he ι in
theorem isProper : IsProper f := by
  have h1 : UniversallyClosed (completedBaseChange₂ f) := by
    haveI := isProper_completedHom f e he ι; infer_instance
  have h2 : UniversallyClosed f :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := f) (g := cmap R)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h1
  exact ⟨⟩

end Main

end IsProperOfProperClosedFibre
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing.IsProperOfProperClosedFibre"

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyConnected f]
    (e : Spec (CommRingCat.of R) ⟶ X) (he : e ≫ f = 𝟙 (Spec (CommRingCat.of R)))
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [IsClosedImmersion ι] [IsProper (pullback.snd f ι)] :
    IsProper f :=
  IsProperOfProperClosedFibre.isProper f e he ι
end S_AlgebraicGeometry_isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing
end FermatProofs
end
section
attribute [-instance] AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyConnected f]
    (e : Spec (CommRingCat.of R) ⟶ X) (he : e ≫ f = 𝟙 (Spec (CommRingCat.of R)))
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [IsClosedImmersion ι] [IsProper (pullback.snd f ι)] :
    IsProper f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing.solution
end
section
namespace FermatProofs.NeronModelAbelianScheme
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace NeronOpenAbelianSubscheme

section Transport

variable {S : Type u} [CommRing S] {X Y : Scheme.{u}}
  {gX : X ⟶ Spec (CommRingCat.of S)} {gY : Y ⟶ Spec (CommRingCat.of S)}

def pushPoint (e : SchemeHomOver gX gY) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of S)}
    (x : SchemeHomOver t gX) : SchemeHomOver t gY :=
  ⟨x.1 ≫ e.1, by rw [Category.assoc, e.2, x.2]⟩

@[scoped simp] theorem pushPoint_coe (e : SchemeHomOver gX gY) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t gX) :
    (pushPoint e x).1 = x.1 ≫ e.1 := rfl

noncomputable def pullPoint (e : SchemeHomOver gX gY) [IsIso e.1] {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of S)} (y : SchemeHomOver t gY) : SchemeHomOver t gX :=
  ⟨y.1 ≫ inv e.1, by
    have h : inv e.1 ≫ gX = gY := by rw [IsIso.inv_comp_eq, e.2]
    rw [Category.assoc, h, y.2]⟩

@[scoped simp] theorem pullPoint_coe (e : SchemeHomOver gX gY) [IsIso e.1] {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of S)} (y : SchemeHomOver t gY) :
    (pullPoint e y).1 = y.1 ≫ inv e.1 := rfl

theorem pullPoint_pushPoint (e : SchemeHomOver gX gY) [IsIso e.1] {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t gX) :
    pullPoint e (pushPoint e x) = x := by
  apply Subtype.ext; simp

theorem pushPoint_pullPoint (e : SchemeHomOver gX gY) [IsIso e.1] {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of S)} (y : SchemeHomOver t gY) :
    pushPoint e (pullPoint e y) = y := by
  apply Subtype.ext; simp

theorem pushPoint_schemeHomOverComp (e : SchemeHomOver gX gY) {T T' : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of S)} {t' : T' ⟶ Spec (CommRingCat.of S)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t gX) :
    pushPoint e (schemeHomOverComp ψ hψ x) = schemeHomOverComp ψ hψ (pushPoint e x) := by
  apply Subtype.ext; simp

theorem pullPoint_schemeHomOverComp (e : SchemeHomOver gX gY) [IsIso e.1] {T T' : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of S)} {t' : T' ⟶ Spec (CommRingCat.of S)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (y : SchemeHomOver t gY) :
    pullPoint e (schemeHomOverComp ψ hψ y) = schemeHomOverComp ψ hψ (pullPoint e y) := by
  apply Subtype.ext; simp

noncomputable def transportLaw (e : SchemeHomOver gX gY) [IsIso e.1] (L : RelativeGroupLaw S gX) :
    RelativeGroupLaw S gY where
  mul t y₁ y₂ := pushPoint e (L.mul t (pullPoint e y₁) (pullPoint e y₂))
  one t := pushPoint e (L.one t)
  inv t y := pushPoint e (L.inv t (pullPoint e y))
  mul_assoc t y₁ y₂ y₃ := by
    simp only [pullPoint_pushPoint, L.mul_assoc]
  one_mul t y := by
    simp only [pullPoint_pushPoint, L.one_mul, pushPoint_pullPoint]
  mul_one t y := by
    simp only [pullPoint_pushPoint, L.mul_one, pushPoint_pullPoint]
  inv_mul_cancel t y := by
    simp only [pullPoint_pushPoint, L.inv_mul_cancel]
  mul_natural t t' ψ hψ y₁ y₂ := by
    rw [← pushPoint_schemeHomOverComp, L.mul_natural t t' ψ hψ, pullPoint_schemeHomOverComp,
      pullPoint_schemeHomOverComp]

theorem abelianSchemePropertyBundle_of_isIso (e : SchemeHomOver gX gY) [IsIso e.1]
    (hX : AbelianSchemePropertyBundle S gX) : AbelianSchemePropertyBundle S gY := by
  have hg : gY = inv e.1 ≫ gX := by rw [IsIso.eq_inv_comp, e.2]
  haveI := hX.smooth
  haveI := hX.proper
  obtain ⟨L⟩ := hX.hasGroupLaw
  refine ⟨?_, ?_, ?_, ⟨transportLaw e L⟩⟩
  · rw [hg]; infer_instance
  · rw [hg]; infer_instance
  · intro s
    have hs := hX.connectedFibres s
    rw [← (Scheme.homeoOfIso (asIso (inv e.1))).isConnected_preimage] at hs
    rw [hg]
    simp [Set.preimage_preimage] at hs
    exact hs

end Transport

section GenericFibre

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {B U : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {gU : U ⟶ Spec (CommRingCat.of R)}

theorem isOpenImmersion_genericFibreRestrict (u : SchemeHomOver gU g) [IsOpenImmersion u.1] :
    IsOpenImmersion (genericFibreRestrict R K g gU u).1 := by
  rw [genericFibreRestrict_coe_eq_pullbackMap g gU u (by rw [Category.comp_id, u.2])
    (by rw [Category.comp_id, Category.id_comp])]
  infer_instance

theorem isClosed_range_genericFibreRestrict (u : SchemeHomOver gU g) [IsProper gU]
    [IsSeparated g] :
    IsClosed (Set.range (genericFibreRestrict R K g gU u).1.base) := by
  haveI : IsProper ((genericFibreRestrict R K g gU u).1 ≫
      pullback.snd g (specGenericFibreInclusion R K)) := by
    rw [(genericFibreRestrict R K g gU u).2]; infer_instance
  haveI : IsProper (genericFibreRestrict R K g gU u).1 :=
    IsProper.of_comp _ (pullback.snd g (specGenericFibreInclusion R K))
  exact (genericFibreRestrict R K g gU u).1.isClosedMap.isClosed_range

theorem nonempty_genericFibre (L : RelativeGroupLaw R gU) :
    Nonempty ↥(pullback gU (specGenericFibreInclusion R K)) := by
  let e := L.one (specGenericFibreInclusion R K)
  let pt : Spec (CommRingCat.of K) ⟶ pullback gU (specGenericFibreInclusion R K) :=
    pullback.lift e.1 (𝟙 _) (by rw [e.2, Category.id_comp])
  exact ⟨pt.base (IsLocalRing.closedPoint K)⟩

end GenericFibre

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {B U : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {gU : U ⟶ Spec (CommRingCat.of R)}

theorem isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion
    (hN : NeronModelPropertyBundle R K g)
    [PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K))]
    (i : U ⟶ B) [IsOpenImmersion i] (hi : i ≫ g = gU)
    (hU : AbelianSchemePropertyBundle R gU) :
    IsIso i ∧ AbelianSchemePropertyBundle R g := by

  have hNU : NeronModelPropertyBundle R K gU :=
    NeronModelInfra.NeronModelPropertyBundle.of_abelianSchemePropertyBundle R K hU
  haveI := hU.proper
  haveI := hN.separated
  obtain ⟨LU⟩ := hU.hasGroupLaw
  let u : SchemeHomOver gU g := ⟨i, hi⟩
  haveI : IsOpenImmersion u.1 := ‹IsOpenImmersion i›
  let uK := genericFibreRestrict R K g gU u

  haveI hopen : IsOpenImmersion uK.1 := isOpenImmersion_genericFibreRestrict K u
  have hclopen : IsClopen (Set.range uK.1.base) :=
    ⟨isClosed_range_genericFibreRestrict K u, uK.1.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range uK.1.base).Nonempty := by
    obtain ⟨p⟩ := nonempty_genericFibre K LU
    exact ⟨uK.1.base p, p, rfl⟩
  have hrange : Set.range uK.1.base = Set.univ := by
    rcases isClopen_iff.mp hclopen with h | h
    · exact absurd h hne.ne_empty
    · exact h
  haveI : Epi uK.1.base := by
    rw [TopCat.epi_iff_surjective, ← Set.range_eq_univ]
    exact hrange
  haveI hisoK : IsIso uK.1 := IsOpenImmersion.isIso uK.1

  let vK : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K))
      (pullback.snd gU (specGenericFibreInclusion R K)) :=
    ⟨inv uK.1, by rw [IsIso.inv_comp_eq, uK.2]⟩
  have hiso : IsIso u.1 :=
    neronTwoModels_isoExtension_isIso (K := K) hNU.neronMapping hN.neronMapping hU.smooth
      hN.smooth vK (IsIso.hom_inv_id uK.1) (IsIso.inv_hom_id uK.1) (u := u) rfl
  haveI : IsIso i := hiso
  exact ⟨hiso, abelianSchemePropertyBundle_of_isIso (⟨i, hi⟩ : SchemeHomOver gU g) hU⟩

end Main

end NeronOpenAbelianSubscheme
p2m_reactivate "FermatProofs.NeronModelAbelianScheme.NeronOpenAbelianSubscheme"

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B U : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {gU : U ⟶ Spec (CommRingCat.of R)}
    (hN : NeronModelPropertyBundle R K g)
    [PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K))]
    (i : U ⟶ B) [IsOpenImmersion i] (hi : i ≫ g = gU)
    (hU : AbelianSchemePropertyBundle R gU) :
    IsIso i ∧ AbelianSchemePropertyBundle R g :=
  NeronOpenAbelianSubscheme.isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion K hN i hi hU
end NeronModelAbelianScheme
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.NeronModelPropertyBundle.isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B U : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {gU : U ⟶ Spec (CommRingCat.of R)}
    (hN : NeronModelPropertyBundle R K g)
    [PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K))]
    (i : U ⟶ B) [IsOpenImmersion i] (hi : i ≫ g = gU)
    (hU : AbelianSchemePropertyBundle R gU) :
    IsIso i ∧ AbelianSchemePropertyBundle R g := by p2m_exact_reverting @_root_.FermatProofs.NeronModelAbelianScheme.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper
attribute [-instance] AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace NeronProperTransfer

theorem geometricallyConnected_of_iso_comp {X Y S : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ S)
    [GeometricallyConnected f] : GeometricallyConnected (e ≫ f) :=
  (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected e f).mpr ‹_›

theorem geometricallyConnected_of_comp_iso {X Y S : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ S)
    {h : X ⟶ S} (hh : e ≫ f = h) [GeometricallyConnected h] : GeometricallyConnected f := by
  have : f = inv e ≫ h := by rw [← hh, IsIso.inv_hom_id_assoc]
  rw [this]
  exact geometricallyConnected_of_iso_comp _ _

theorem connectedSpace_pullback_comp {X S : Scheme.{u}} (f : X ⟶ S) {k K' : Type u} [Field k] [Field K']
    (ι : Spec (CommRingCat.of k) ⟶ S) (y' : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of k))
    [GeometricallyConnected (pullback.snd f ι)] : ConnectedSpace ↥(pullback f (y' ≫ ι)) := by
  have h : ConnectedSpace ↥(pullback (pullback.snd f ι) y') :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := pullback.snd f ι))
      K' y'
  exact ((pullbackLeftPullbackSndIso f ι y').hom.homeomorph.connectedSpace_iff).mp h

section DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_eq_comp_or (K' : Type u) [Field K'] (φ : R →+* K') :
    (∃ ψ : K →+* K', φ = ψ.comp (algebraMap R K)) ∨
      ∃ ψ : IsLocalRing.ResidueField R →+* K', φ = ψ.comp (IsLocalRing.residue R) := by
  by_cases hinj : Function.Injective φ
  · left
    refine ⟨IsFractionRing.lift hinj, ?_⟩
    ext x
    simp [IsFractionRing.lift_algebraMap]
  · right
    haveI : IsLocalHom φ := by
      constructor
      intro a ha
      by_contra hna

      have hker : RingHom.ker φ ≠ ⊥ := by
        intro h
        exact hinj ((RingHom.injective_iff_ker_eq_bot φ).mpr h)
      haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
      have hmax : (RingHom.ker φ).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hker
      have hle : IsLocalRing.maximalIdeal R = RingHom.ker φ :=
        (IsLocalRing.eq_maximalIdeal hmax).symm
      have ha' : a ∈ RingHom.ker φ := hle ▸ (IsLocalRing.mem_maximalIdeal a).mpr hna
      rw [RingHom.mem_ker] at ha'
      exact ha.ne_zero ha'
    refine ⟨IsLocalRing.ResidueField.lift φ, ?_⟩
    exact (IsLocalRing.ResidueField.lift_comp_residue φ).symm

theorem geometricallyConnected_of_fibres {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [GeometricallyConnected (pullback.snd f (specGenericFibreInclusion R K))]
    [GeometricallyConnected (pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))] :
    GeometricallyConnected f := by
  rw [geometricallyConnected_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K' _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  rcases exists_eq_comp_or K K' φ.hom with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
  · have hy : Spec.map φ = Spec.map (CommRingCat.ofHom ψ) ≫ specGenericFibreInclusion R K := by
      rw [specGenericFibreInclusion_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hψ]
      rfl
    rw [hy]
    exact connectedSpace_pullback_comp f _ _
  · have hy : Spec.map φ =
        Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hψ]
      rfl
    rw [hy]
    exact connectedSpace_pullback_comp f _ _

theorem specGeneric_ne_specClosed (x : Spec (CommRingCat.of K))
    (y : Spec (CommRingCat.of (IsLocalRing.ResidueField R))) :
    (specGenericFibreInclusion R K) x ≠
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) y := by
  intro h
  rw [specGenericFibreInclusion_eq, Spec.map_apply, Spec.map_apply] at h
  have h1 : (PrimeSpectrum.comap (algebraMap R K) x).asIdeal = ⊥ := by
    rw [PrimeSpectrum.comap_asIdeal]
    have hx : x.asIdeal = ⊥ := by
      haveI : x.asIdeal.IsPrime := x.2
      exact (Ideal.eq_bot_of_prime x.asIdeal)
    rw [hx, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]
  have h2 : (PrimeSpectrum.comap (IsLocalRing.residue R) y).asIdeal = IsLocalRing.maximalIdeal R := by
    rw [PrimeSpectrum.comap_asIdeal]
    have hy : y.asIdeal = ⊥ := by
      haveI : y.asIdeal.IsPrime := y.2
      exact (Ideal.eq_bot_of_prime y.asIdeal)
    rw [hy, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
  have h' := congrArg (fun p => p.asIdeal) h
  simp only [CommRingCat.hom_ofHom] at h'
  rw [h1, h2] at h'
  exact IsDiscreteValuationRing.not_a_field R h'.symm

end DVR

theorem connectedSpace_of_bundle {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    (h : AbelianSchemePropertyBundle k f) : ConnectedSpace X := by
  haveI : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of k)))
  have hs := h.connectedFibres s
  have huniv : f.base ⁻¹' {s} = Set.univ := by
    ext x; simp [Subsingleton.elim (f.base x) s]
  rw [huniv] at hs
  exact connectedSpace_iff_univ.mpr hs

theorem geometricallyConnected_of_connectedSpace {k : Type u} [Field k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) : GeometricallyConnected f := by
  obtain ⟨G₀, i, L₀, hopen, _hcl, _hirr, _hgi, hgc, hrange, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
      k L
  haveI := hopen
  haveI := hgc
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  haveI : Epi i.base := (TopCat.epi_iff_surjective _).mpr hsurj
  haveI : IsIso i := IsOpenImmersion.isIso i
  exact geometricallyConnected_of_comp_iso i f rfl

end NeronProperTransfer

open NeronProperTransfer in

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    (hN : NeronModelPropertyBundle R K g)
    (hBK : AbelianSchemePropertyBundle K (pullback.snd g (specGenericFibreInclusion R K)))
    (hproper : ∀ (G₀ : Scheme.{u})
        (i : G₀ ⟶ pullback g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
        [IsOpenImmersion i],
        Set.range i =
          connectedComponent
            (((LB.baseChange (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).one
                (𝟙 (Spec (CommRingCat.of (IsLocalRing.ResidueField R))))).1
              (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) →
        IsProper (i ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    AbelianSchemePropertyBundle R g := by
  classical
  haveI : Smooth g := hN.smooth
  haveI : IsSeparated g := hN.separated
  haveI : LocallyOfFiniteType g := hN.locallyOfFiniteType
  haveI : QuasiCompact g := hN.quasiCompact
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian g
  set k : Type u := IsLocalRing.ResidueField R with hk
  set ι : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) with hι
  haveI : IsClosedImmersion ι :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  set ιK := specGenericFibreInclusion R K with hιK

  obtain ⟨U, iU, LU, hopenU, hrangeU, hpreU, hcomplU, -, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion
      LB ι
  haveI := hopenU

  let j : pullback (iU ≫ g) ι ⟶ pullback g ι :=
    pullback.map (iU ≫ g) ι g ι iU (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hj_snd : j ≫ pullback.snd g ι = pullback.snd (iU ≫ g) ι := by
    simp only [j, pullback.map, pullback.lift_snd, Category.comp_id]
  have hrange_j : Set.range j =
      connectedComponent (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of k)))).1
        (IsLocalRing.closedPoint k)) := by
    rw [Scheme.Pullback.range_map, ← hpreU]
    simp [Set.range_id]
  haveI : IsProper (pullback.snd (iU ≫ g) ι) := by
    rw [← hj_snd]; exact hproper _ j hrange_j
  haveI : GeometricallyConnected (pullback.snd (iU ≫ g) ι) := by
    obtain ⟨G₀, i₀, L₀, hopen₀, -, -, -, hgc₀, hrange₀, -⟩ :=
      GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
        k (LB.baseChange ι)
    haveI := hopen₀
    haveI := hgc₀
    let e := IsOpenImmersion.isoOfRangeEq j i₀ (hrange_j.trans hrange₀.symm)
    have he : e.hom ≫ (i₀ ≫ pullback.snd g ι) = pullback.snd (iU ≫ g) ι := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hj_snd]
    rw [← he]
    exact geometricallyConnected_of_iso_comp _ _

  haveI : ConnectedSpace ↥(pullback g ιK) := connectedSpace_of_bundle hBK
  haveI : GeometricallyConnected (pullback.snd g ιK) :=
    geometricallyConnected_of_connectedSpace _ (LB.baseChange ιK)
  let jK : pullback (iU ≫ g) ιK ⟶ pullback g ιK :=
    pullback.map (iU ≫ g) ιK g ιK iU (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hjK_snd : jK ≫ pullback.snd g ιK = pullback.snd (iU ≫ g) ιK := by
    simp only [jK, pullback.map, pullback.lift_snd, Category.comp_id]
  have hjK_surj : Function.Surjective jK := by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_map, Set.eq_univ_iff_forall]
    intro z
    refine ⟨?_, by simp⟩
    show pullback.fst g ιK z ∈ Set.range iU
    apply hcomplU
    rintro ⟨w, hw⟩
    have h1 : g (pullback.fst g ι w) = ι (pullback.snd g ι w) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    have h2 : g (pullback.fst g ιK z) = ιK (pullback.snd g ιK z) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [hw, h2] at h1
    exact specGeneric_ne_specClosed K _ _ h1
  haveI : GeometricallyConnected (pullback.snd (iU ≫ g) ιK) := by
    haveI : Epi jK.base := (TopCat.epi_iff_surjective _).mpr hjK_surj
    haveI : IsIso jK := IsOpenImmersion.isIso jK
    rw [← hjK_snd]
    exact geometricallyConnected_of_iso_comp _ _

  haveI : GeometricallyConnected (iU ≫ g) := geometricallyConnected_of_fibres K (iU ≫ g)
  haveI : IsProper (iU ≫ g) :=
    AlgebraicGeometry.isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing (iU ≫ g)
      (LU.one (𝟙 _)).1 (LU.one (𝟙 _)).2 ι
  have hU : AbelianSchemePropertyBundle R (iU ≫ g) :=
    { smooth := inferInstance
      proper := inferInstance
      connectedFibres := fun s => (iU ≫ g).isConnected_preimage_singleton s
      hasGroupLaw := ⟨LU⟩ }

  haveI : PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K)) := inferInstance
  exact (NeronModelInfra.NeronModelPropertyBundle.isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion K hN iU
    rfl hU).2
end S_GoodReductionJacobian_RelativeGroupLaw_abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper
end FermatProofs
end
section
attribute [-instance] AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
attribute [-instance] ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule instTopologicallyFGOfFiniteType
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    (hN : NeronModelPropertyBundle R K g)
    (hBK : AbelianSchemePropertyBundle K (pullback.snd g (specGenericFibreInclusion R K)))
    (hproper : ∀ (G₀ : Scheme.{u})
        (i : G₀ ⟶ pullback g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
        [IsOpenImmersion i],
        Set.range i =
          connectedComponent
            (((LB.baseChange (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).one
                (𝟙 (Spec (CommRingCat.of (IsLocalRing.ResidueField R))))).1
              (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) →
        IsProper (i ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    AbelianSchemePropertyBundle R g := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_isProper.solution
end
