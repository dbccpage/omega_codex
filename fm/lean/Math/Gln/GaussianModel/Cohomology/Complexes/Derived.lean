import Gln.GaussianModel.Ramanujan.Module.Large.ExactSums
import Gln.GaussianModel.Ramanujan.Module.Large.SerreQuotient
import Gln.GaussianModel.Ramanujan.Stability.Triangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Localization.Linear
import Mathlib.CategoryTheory.Shift.Linear

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits RamanujanBound Functor
open RamanujanBound.Serre (Within IsoMod)
open HomotopyCategory (quotient)
set_option backward.isDefEq.respectTransparency false

variable {A A' T : Type*} [Category A] [Abelian A] [Category A'] [Abelian A'] [Category T] (P : ObjectProperty A) [P.IsSerreClass]
  (P' : ObjectProperty A') [P'.IsSerreClass]

def Derived.null : ObjectProperty (HomotopyCategory A (.up ℤ)) := fun K => ∀ j, P ((HomotopyCategory.homologyFunctor A _ j).obj K)

instance : (Derived.null P).IsClosedUnderIsomorphisms := ⟨fun e h j => P.prop_of_iso (mapIso _ e) (h j)⟩

instance : (Derived.null P).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, fun _ => P.prop_of_isZero (map_isZero _ (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun E h j => P.prop_of_iso (((HomotopyCategory.homologyFunctor A _ 0).shiftIso n j _ rfl).app E).symm (h _)⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t h h' j => P.prop_X₂_of_exact ((HomotopyCategory.homologyFunctor A _ j).map_distinguished_exact _ t) (h j) (h' j)

def Derived := (Derived.null P).trW.Localization

namespace Derived

instance instCategory : Category (Derived P) := inferInstanceAs (Category (null P).trW.Localization)
instance instPreadditive : Preadditive (Derived P) := inferInstanceAs (Preadditive (null P).trW.Localization)
instance : HasZeroObject (Derived P) := inferInstanceAs (HasZeroObject (null P).trW.Localization)
instance : HasShift (Derived P) ℤ := inferInstanceAs (HasShift (null P).trW.Localization ℤ)
instance (n : ℤ) : (shiftFunctor (Derived P) n).Additive := inferInstanceAs (shiftFunctor (null P).trW.Localization n).Additive
instance : Pretriangulated (Derived P) := inferInstanceAs (Pretriangulated (null P).trW.Localization)
instance : CategoryTheory.IsTriangulated (Derived P) := inferInstanceAs (CategoryTheory.IsTriangulated (null P).trW.Localization)

def HomotopyToDerived : HomotopyCategory A (.up ℤ) ⥤ Derived P := (null P).trW.Q

instance : (HomotopyToDerived P).IsLocalization (null P).trW := inferInstanceAs ((null P).trW.Q.IsLocalization _)
instance : (HomotopyToDerived P).CommShift ℤ := inferInstanceAs ((null P).trW.Q.CommShift ℤ)
instance : (HomotopyToDerived P).IsTriangulated := inferInstanceAs (null P).trW.Q.IsTriangulated
instance : (HomotopyToDerived P).EssSurj := Localization.essSurj _ (null P).trW
instance : (HomotopyToDerived P).mapArrow.EssSurj := Localization.essSurj_mapArrow _ (null P).trW

def Q : CochainComplex A ℤ ⥤ Derived P := quotient _ _ ⋙ HomotopyToDerived P

instance : (Q P).Additive := inferInstanceAs (quotient _ _ ⋙ HomotopyToDerived P).Additive
instance : (Q P).EssSurj := inferInstanceAs (quotient _ _ ⋙ HomotopyToDerived P).EssSurj
instance : (Q P).CommShift ℤ := inferInstanceAs ((quotient _ _ ⋙ HomotopyToDerived P).CommShift ℤ)

def of : A ⥤ Derived P := HomologicalComplex.single _ (.up ℤ) 0 ⋙ Q P

instance : (of P).Additive := inferInstanceAs (_ ⋙ Q P).Additive

section
variable (k : Type*) [CommRing k] [CategoryTheory.Linear k A]
instance instLinear : CategoryTheory.Linear k (Derived P) := Localization.linear k (HomotopyToDerived P) (null P).trW
instance : (HomotopyToDerived P).Linear k := Localization.functor_linear ..
instance : (Q P).Linear k := inferInstanceAs ((quotient _ _ ⋙ HomotopyToDerived P).Linear k)
instance : (of P).Linear k := inferInstanceAs ((CochainComplex.singleFunctor A 0 ⋙ Q P).Linear k)
instance (n : ℤ) : (shiftFunctor (Derived P) n).Linear k := Shift.linear_of_localization k (HomotopyToDerived P) (null P).trW n
end

variable {P} {K L : CochainComplex A ℤ} {M N : A} {E F G : Derived P} {j n : ℤ}

def cx (E : Derived P) : CochainComplex A ℤ := E.as.obj.as

theorem exists_Q (E : Derived P) : ∃ K, (Q P).obj K = E := ⟨E.cx, rfl⟩

theorem null_iff : null P ((quotient _ _).obj K) ↔ Within P K :=
  forall_congr' fun j => P.prop_iff_of_iso ((HomotopyCategory.homologyFunctorFactors A _ j).app K)

theorem isZero_Qh_iff {E} : IsZero ((HomotopyToDerived P).obj E) ↔ null P E := by
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · obtain ⟨F, s, ⟨Z, g, _, t, z⟩, e⟩ := (MorphismProperty.map_eq_iff_precomp (HomotopyToDerived P) (null P).trW (𝟙 E) 0).1 (h.eq_of_src ..)
    obtain rfl : s = 0 := by simpa using e
    let H := HomotopyCategory.homologyFunctor A (.up ℤ) j
    have : Mono (H.map g) := (H.map_distinguished_exact _ t).mono_g (H.map_zero ..)
    exact P.prop_of_mono (H.map g) (z j)
  · have t := IsTri.zero_id (isZero_zero _) E
    exact (t.map (HomotopyToDerived P)).isIso_left.1 (Localization.inverts _ _ _ ((t.trW_iff (null P)).2 h))

theorem isZero_Q_iff : IsZero ((Q P).obj K) ↔ Within P K := isZero_Qh_iff.trans null_iff

variable (P) in
theorem isTri_cone (f : K ⟶ L) : IsTri ((Q P).map f) ((Q P).map (CochainComplex.mappingCone.inr f)) :=
  (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)).map (HomotopyToDerived P)

theorem isIso_Q_iff (f : K ⟶ L) : IsIso ((Q P).map f) ↔ IsoMod P f :=
  (isTri_cone P f).isIso_left.trans (isZero_Q_iff.trans (Serre.isoMod_iff_cone f).symm)

instance (f : K ⟶ L) [h : QuasiIso f] : IsIso ((Q P).map f) :=
  (isIso_Q_iff f).2 fun j => ObjectProperty.isomorphisms_le_isoModSerre _ _ ((quasiIsoAt_iff_isIso_homologyMap f j).1 (h.quasiIsoAt j))

theorem isIso_of_iff (f : M ⟶ N) : IsIso ((of P).map f) ↔ P.isoModSerre f := by
  refine ((isIso_Q_iff _).trans ⟨(· 0), fun h j => ?_⟩).trans
    (P.isoModSerre.arrow_mk_iso_iff (Arrow.isoOfNatIso (HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0) (.mk f)))
  obtain rfl | n := eq_or_ne j 0
  · exact h
  · have z (M : A) := HomologicalComplex.isZero_single_obj_homology (.up ℤ) _ M j n
    exact ObjectProperty.isomorphisms_le_isoModSerre _ _ ((z M).isIso (z N) _)

theorem exists_left_fraction (f : (Q P).obj K ⟶ (Q P).obj L) :
    ∃ (Y : _) (u : K ⟶ Y) (s : L ⟶ Y), IsIso ((Q P).map s) ∧ f ≫ (Q P).map s = (Q P).map u := by
  obtain ⟨@⟨⟨Y⟩, ⟨u : K ⟶ Y⟩, ⟨s : L ⟶ Y⟩, h⟩, e⟩ := Localization.exists_leftFraction (HomotopyToDerived P) (null P).trW f
  have i : IsIso ((Q P).map s) := Localization.inverts (HomotopyToDerived P) _ _ h
  exact ⟨Y, u, s, i, (IsIso.eq_comp_inv _).1 e⟩

theorem exists_right_fraction (f : (Q P).obj K ⟶ (Q P).obj L) :
    ∃ (Y : _) (u : Y ⟶ L) (s : Y ⟶ K), IsIso ((Q P).map s) ∧ (Q P).map s ≫ f = (Q P).map u := by
  obtain ⟨@⟨⟨Y⟩, ⟨s : Y ⟶ K⟩, h, ⟨u : Y ⟶ L⟩⟩, e⟩ := Localization.exists_rightFraction (HomotopyToDerived P) (null P).trW f
  have i : IsIso ((Q P).map s) := Localization.inverts (HomotopyToDerived P) _ _ h
  exact ⟨Y, u, s, i, (IsIso.eq_inv_comp _).1 e⟩

theorem exists_homotopy {f : K ⟶ L} (h : (Q P).map f = 0) : ∃ (Y : _) (s : L ⟶ Y), IsIso ((Q P).map s) ∧ Nonempty (Homotopy (f ≫ s) 0) := by
  obtain ⟨⟨Y⟩, ⟨s⟩, i, z⟩ := (MorphismProperty.map_eq_iff_postcomp (HomotopyToDerived P) (null P).trW ((quotient _ _).map f) 0).1 (h.trans (Functor.map_zero ..).symm)
  exact ⟨Y, s, Localization.inverts (HomotopyToDerived P) _ _ i, ⟨HomotopyCategory.homotopyOfEq _ _ (z.trans (zero_comp.trans (Functor.map_zero ..).symm))⟩⟩

variable (P)

open CochainComplex.mappingCone in
theorem isTri_of_quot {S : ShortComplex (CochainComplex A ℤ)} (h : ∀ n, ((S.map (HomologicalComplex.eval _ _ n)).map (Serre.q P)).ShortExact) :
    IsTri ((Q P).map S.f) ((Q P).map S.g) := by
  have : IsIso ((Q P).map (descShortComplex S)) := (isIso_Q_iff _).2 fun j => by
    have := quasiIso_descShortComplex (HomologicalComplex.shortExact_of_degreewise_shortExact (S.map ((Serre.q P).mapHomologicalComplex _)) h)
    refine (Serre.isIso_q ..).1 ((NatIso.isIso_map_iff (Serre.homologyIso (Serre.q P) j) _).1 ?_)
    rw [Functor.comp_map, ← mapHomologicalComplexIso_hom_descShortComplex]
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ j))
  rw [← inr_descShortComplex S, Functor.map_comp]; exact (isTri_cone P S.f).comp_iso _

theorem isTri_Q {S : ShortComplex (CochainComplex A ℤ)} (h : S.ShortExact) : IsTri ((Q P).map S.f) ((Q P).map S.g) :=
  isTri_of_quot P fun _ => (h.map_of_exact _).map_of_exact _

theorem isTri_of' {S : ShortComplex A} (h : (S.map (Serre.q P)).ShortExact) : IsTri ((of P).map S.f) ((of P).map S.g) := by
  refine isTri_of_quot P (S := S.map (HomologicalComplex.single _ (.up ℤ) 0)) fun n => ?_
  obtain rfl | k := eq_or_ne n 0
  · exact ShortComplex.shortExact_of_iso ((Serre.q _).mapShortComplex.mapIso (S.mapNatIso (HomologicalComplex.singleCompEvalIsoSelf _ (.up ℤ) 0).symm)) h
  · have z (M : A) := (Serre.q P).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) _ M n k)
    exact .mk' (ShortComplex.exact_of_isZero_X₂ _ (z _)) ((z _).mono _) ((z _).epi _)

theorem isTri_of {S : ShortComplex A} (h : S.ShortExact) : IsTri ((of P).map S.f) ((of P).map S.g) := isTri_of' P (h.map_of_exact _)

variable {P}

@[simps] def natTrans {Φ Ψ : Derived P ⥤ T} (τ : Q P ⋙ Φ ⟶ Q P ⋙ Ψ) : Φ ⟶ Ψ where
  app E := τ.app E.cx
  naturality E F f := by
    obtain ⟨K, rfl⟩ := exists_Q E
    obtain ⟨L, rfl⟩ := exists_Q F
    obtain ⟨Y, u, s, _, e⟩ := exists_right_fraction f
    have n {K L} (u : K ⟶ L) : Φ.map ((Q P).map u) ≫ τ.app L = τ.app K ≫ Ψ.map ((Q P).map u) := τ.naturality u
    change _ ≫ τ.app L = τ.app K ≫ _
    rw [← cancel_epi (Φ.map ((Q P).map s)), ← Φ.map_comp_assoc, e, n, reassoc_of% n, ← Ψ.map_comp, e]

def natIso {Φ Ψ : Derived P ⥤ T} (e : Q P ⋙ Φ ≅ Q P ⋙ Ψ) : Φ ≅ Ψ := NatIso.ofComponents (fun E => e.app E.cx) fun f => (natTrans e.hom).naturality f

section
variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (Φ : HomotopyCategory A (.up ℤ) ⥤ T) [Φ.CommShift ℤ] [Φ.IsTriangulated] (h : ∀ K, Within P K → IsZero (Φ.obj ((quotient _ _).obj K)))

def descend : Derived P ⥤ T := Localization.Construction.lift (W := (null P).trW) Φ fun _ _ _ ⟨Z, _, w, t, z⟩ =>
  (IsTri.map ⟨w, t⟩ Φ).isIso_left.2 (h Z.as (null_iff.1 z))

theorem descend_Qh {K L} (f : K ⟶ L) : (descend Φ h).map ((HomotopyToDerived P).map f) = Φ.map f :=
  eq_of_heq (hcongr_hom (show HomotopyToDerived P ⋙ descend Φ h = Φ from Localization.Construction.fac (W := (null P).trW) Φ _) f)

def descendIso : HomotopyToDerived P ⋙ descend Φ h ≅ Φ :=
  NatIso.ofComponents (fun _ => .refl _) fun f => (Category.comp_id _).trans ((descend_Qh Φ h f).trans (Category.id_comp _).symm)

instance : Localization.Lifting (HomotopyToDerived P) (null P).trW Φ (descend Φ h) := ⟨descendIso Φ h⟩
instance : (descend Φ h).CommShift ℤ := commShiftOfLocalization (HomotopyToDerived P) (null P).trW ℤ Φ _
instance : NatTrans.CommShift (descendIso Φ h).hom ℤ := NatTrans.commShift_iso_hom_of_localization (HomotopyToDerived P) (null P).trW ℤ Φ (descend Φ h)
instance : (descend Φ h).IsTriangulated := isTriangulated_of_precomp_iso (descendIso Φ h)

end

variable (P)

class Derives (Φ : A ⥤ A') [Φ.Additive] : Prop where
  out (K : CochainComplex A ℤ) : Within P K → Within P' ((Φ.mapHomologicalComplex _).obj K)

variable (Φ Ψ : A ⥤ A') [Φ.Additive] [Ψ.Additive]

theorem Derives.of_exact [Φ.PreservesHomology] (h : ∀ M, P M → P' (Φ.obj M)) : Derives P P' Φ := ⟨fun _ w => w.map Φ h⟩

variable [Derives P P' Φ] [Derives P P' Ψ]

def derive : Derived P ⥤ Derived P' := descend (Φ.mapHomotopyCategory _ ⋙ HomotopyToDerived P') fun K h => isZero_Q_iff.2 (Derives.out K h)

instance : (derive P P' Φ).CommShift ℤ := by unfold derive; infer_instance
instance : (derive P P' Φ).IsTriangulated := inferInstanceAs (descend (Φ.mapHomotopyCategory _ ⋙ HomotopyToDerived P') _).IsTriangulated

theorem derive_obj (K) : (derive P P' Φ).obj ((Q P).obj K) = (Q P').obj ((Φ.mapHomologicalComplex _).obj K) := rfl

theorem derive_map (f : K ⟶ L) : (derive P P' Φ).map ((Q P).map f) = (Q P').map ((Φ.mapHomologicalComplex _).map f) := descend_Qh ..

def deriveQ : Q P ⋙ derive P P' Φ ≅ Φ.mapHomologicalComplex _ ⋙ Q P' :=
  NatIso.ofComponents (fun _ => .refl _) fun f => (Category.comp_id _).trans ((derive_map P P' Φ f).trans (Category.id_comp _).symm)

def deriveOf : of P ⋙ derive P P' Φ ≅ Φ ⋙ of P' :=
  isoWhiskerLeft (HomologicalComplex.single _ _ 0) (deriveQ P P' Φ) ≪≫ isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex Φ _ 0) (Q P')

variable {Φ Ψ} in
def deriveMap (τ : Φ ⟶ Ψ) : derive P P' Φ ⟶ derive P P' Ψ := natTrans
  ⟨fun K => (Q P').map ((τ.mapHomologicalComplex _).app K), fun _ _ f => by
    rw [Functor.comp_map, Functor.comp_map, derive_map, derive_map]; exact (whiskerRight (τ.mapHomologicalComplex _) (Q P')).naturality f⟩

variable {Φ Ψ} in
def deriveIso (e : Φ ≅ Ψ) : derive P P' Φ ≅ derive P P' Ψ :=
  NatIso.ofComponents (fun E => (Q P').mapIso ((NatIso.mapHomologicalComplex e _).app E.cx)) fun f => (deriveMap P P' e.hom).naturality f

def deriveId {Θ : A ⥤ A} [Θ.Additive] [Derives P P Θ] (e : Θ ≅ 𝟭 _) : derive P P Θ ≅ 𝟭 _ :=
  natIso <| NatIso.ofComponents (fun K => (Q P).mapIso ((NatIso.mapHomologicalComplex e _).app K)) fun f => by
    rw [Functor.comp_map, derive_map]; exact (whiskerRight (e.hom.mapHomologicalComplex _) (Q P)).naturality f

variable {Φ} in
def deriveComp {B : Type*} [Category B] [Abelian B] (P'' : ObjectProperty B) [P''.IsSerreClass] {Φ' : A' ⥤ B} {Θ : A ⥤ B} [Φ'.Additive] [Θ.Additive]
    [Derives P' P'' Φ'] [Derives P P'' Θ] (e : Φ ⋙ Φ' ≅ Θ) : derive P P' Φ ⋙ derive P' P'' Φ' ≅ derive P P'' Θ :=
  natIso <| NatIso.ofComponents (fun K => (Q P'').mapIso ((NatIso.mapHomologicalComplex e _).app K)) fun f => by
    rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, derive_map, derive_map]
    refine (derive_map P' P'' Φ' ((Φ.mapHomologicalComplex _).map f) =≫ _).trans ?_
    exact (whiskerRight (e.hom.mapHomologicalComplex _) (Q P'')).naturality f

instance (k : Type*) [CommRing k] [CategoryTheory.Linear k A] [CategoryTheory.Linear k A'] [Φ.Linear k] : (derive P P' Φ).Linear k :=
  letI : Localization.Lifting (HomotopyToDerived P) (null P).trW (Φ.mapHomotopyCategory _ ⋙ HomotopyToDerived P') (derive P P' Φ) := ⟨descendIso ..⟩
  (Localization.functor_linear_iff (HomotopyToDerived P) (null P).trW k (Φ.mapHomotopyCategory _ ⋙ HomotopyToDerived P') _).1 inferInstance

variable {P}

def ExactAt (E : Derived P) (j : ℤ) : Prop := P (E.cx.homology j)

theorem exactAt_Q : ((Q P).obj K).ExactAt j ↔ P (K.homology j) := .rfl

theorem isZero_iff_exactAt : IsZero E ↔ ∀ j, E.ExactAt j := isZero_Q_iff (K := E.cx)

theorem exactAt_of (M : A) (h : j ≠ 0) : ((of P).obj M).ExactAt j := P.prop_of_isZero (HomologicalComplex.isZero_single_obj_homology _ _ M j h)

theorem isZero_of_iff : IsZero ((of P).obj M) ↔ P M := by
  rw [← P.prop_iff_of_iso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M), isZero_iff_exactAt]
  exact ⟨(· 0), fun h j => (eq_or_ne j 0).elim (· ▸ h) (exactAt_of M)⟩

section
attribute [local instance] HasDerivedCategory.standard

variable (P) in
private theorem exists_functor : ∃ (Φ : Derived P ⥤ DerivedCategory (Serre.Quot P)) (_ : Φ.CommShift ℤ), Φ.IsTriangulated ∧
    ∀ E j, E.ExactAt j ↔ IsZero ((DerivedCategory.homologyFunctor _ j).obj (Φ.obj E)) :=
  have e (K : CochainComplex A ℤ) j : P (K.homology j) ↔ IsZero ((DerivedCategory.homologyFunctor _ j).obj
      (((Serre.q P).mapHomotopyCategory _ ⋙ DerivedCategory.Qh).obj ((quotient _ _).obj K))) :=
    (Serre.isZero_q P).symm.trans ((DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫ (Serre.homologyIso (Serre.q P) j).app K).symm.isZero_iff
  ⟨descend ((Serre.q P).mapHomotopyCategory _ ⋙ DerivedCategory.Qh) fun K h => Serre.isZero_Q_of_within (h.map (P' := IsZero) (Serre.q P) fun _ => (Serre.isZero_q P).2),
    inferInstance, inferInstance, fun E => e E.cx⟩

theorem ExactAt.of_iso (h : E.ExactAt j) (e : E ≅ F) : F.ExactAt j :=
  have ⟨Φ, _, _, c⟩ := exists_functor P
  (c ..).2 (((c ..).1 h).of_iso (mapIso _ (Φ.mapIso e.symm)))

theorem ExactAt.ext (t : IsExt E F G) (h : E.ExactAt j) (h' : G.ExactAt j) : F.ExactAt j :=
  have ⟨Φ, _, _, c⟩ := exists_functor P
  (c ..).2 (Serre.prop_of_isExt (P := IsZero) (t.map Φ) ((c ..).1 h) ((c ..).1 h'))

@[simp] theorem exactAt_shift : ExactAt (E⟦n⟧) j ↔ E.ExactAt (j + n) := by
  obtain ⟨Φ, _, _, c⟩ := exists_functor P
  rw [c, c, add_comm]
  exact (mapIso _ ((Φ.commShiftIso n).app E)).isZero_iff.trans (Serre.prop_shift (P := IsZero))

end

theorem isIso_truncLE (h : ∀ j > n, P (K.homology j)) : IsIso ((Q P).map (K.ιTruncLE n)) := (isIso_Q_iff _).2 fun j => by
  obtain l | l := le_or_gt j n
  · exact P.isomorphisms_le_isoModSerre _ ((quasiIsoAt_iff_isIso_homologyMap ..).1 (K.quasiIsoAt_ιTruncLE n j l))
  · exact (Serre.isIso_q ..).1 ((map_isZero _ ((K.truncLE n).isZero_of_isLE n j l)).isIso ((Serre.isZero_q P).2 (h j l)) _)

theorem isIso_truncGE (h : ∀ j < n, P (K.homology j)) : IsIso ((Q P).map (K.πTruncGE n)) := (isIso_Q_iff _).2 fun j => by
  obtain l | l := le_or_gt n j
  · exact P.isomorphisms_le_isoModSerre _ ((quasiIsoAt_iff_isIso_homologyMap ..).1 (K.quasiIsoAt_πTruncGE n j l))
  · exact (Serre.isIso_q ..).1 (((Serre.isZero_q P).2 (h j l)).isIso (map_isZero _ ((K.truncGE n).isZero_of_isGE n j l)) _)

theorem perp (n : ℤ) (h : ∀ j > n, E.ExactAt j) (h' : ∀ j ≤ n, F.ExactAt j) : Perp E F := fun f => by
  obtain ⟨K, rfl⟩ := exists_Q E
  obtain ⟨L, rfl⟩ := exists_Q F
  obtain ⟨Y, u, s, _, e⟩ := exists_left_fraction f
  have := isIso_truncLE (K := K) h
  have := isIso_truncGE (P := P) (K := Y) (n := n + 1) fun j l => (h' j (by omega)).of_iso (asIso ((Q P).map s))
  have z : K.ιTruncLE n ≫ u ≫ Y.πTruncGE (n + 1) = 0 := HomologicalComplex.hom_ext _ _ fun j => (le_or_gt j n).elim
    (fun l => ((Y.truncGE (n + 1)).isZero_of_isStrictlyGE (n + 1) j).eq_of_tgt ..) fun l => ((K.truncLE n).isZero_of_isStrictlyLE n j).eq_of_src ..
  simpa [← e] using (Q P).congr_map z

theorem exists_trunc (E : Derived P) (n : ℤ) : ∃ F G, IsExt F E G ∧ (∀ j > n, F.ExactAt j) ∧ ∀ j ≤ n, G.ExactAt j :=
  ⟨(Q P).obj (E.cx.truncLE n), (Q P).obj (E.cx.truncGE (n + 1)),
    (isTri_Q P (E.cx.shortComplexTruncLE_shortExact n)).isExt.iso₃ (asIso ((Q P).map (E.cx.shortComplexTruncLEX₃ToTruncGE n _ rfl))),
    fun j l => P.prop_of_isZero ((E.cx.truncLE n).isZero_of_isLE n j l), fun j l => P.prop_of_isZero ((E.cx.truncGE (n + 1)).isZero_of_isGE (n + 1) j)⟩

theorem preservesSums {ι : Type} [HasCoproductsOfShape ι A] [HasExactColimitsOfShape (Discrete ι) A]
    (h : ∀ F : Discrete ι ⥤ A, (∀ j, P (F.obj j)) → P (colimit F)) : PreservesColimitsOfShape (Discrete ι) (Q P) :=
  have _i (K : ι → CochainComplex A ℤ) := Serre.preserves_sigma (HomotopyToDerived P) (null P).trW K fun _ _ i => (isIso_Q_iff _).2 <|
    Serre.isoMod_family (P := P) (S := colim) (T := colim) (fun _ => preservesColimitNatIso _) h _ fun j => (isIso_Q_iff _).1 (i j.as)
  preservesColimitsOfShape_of_discrete (quotient _ _ ⋙ HomotopyToDerived P)

theorem preservesSums_of_Q {ι : Type} [HasCoproductsOfShape ι A] [PreservesColimitsOfShape (Discrete ι) (Q P)] (Φ : Derived P ⥤ T)
    (_ : PreservesColimitsOfShape (Discrete ι) (Q P ⋙ Φ)) : PreservesColimitsOfShape (Discrete ι) Φ := ⟨fun {F} =>
  have ⟨K, ⟨e⟩⟩ := Serre.exists_family (Q P) F
  have := preservesColimit_of_preserves_colimit_cocone (F := Φ) (isColimitOfPreserves (Q P) (coproductIsCoproduct K))
    (isColimitOfPreserves (Q P ⋙ Φ) (coproductIsCoproduct K))
  preservesColimit_of_iso_diagram _ e⟩

end Derived
end GaussianCohomology.Cut
