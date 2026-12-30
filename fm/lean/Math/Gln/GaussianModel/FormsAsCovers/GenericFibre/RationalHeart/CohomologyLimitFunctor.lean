import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.ScalarMatrixAction
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.FiniteLengthModules

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Filter Topology RamanujanBound RamanujanBound.Axes RamanujanBound.Descent Functor
open GrMod (mapCoefficientsFunctor eval)
open scoped NNReal

instance instIsHomologicalCompOfAdditiveOfPreservesFiniteLimitsOfPreservesFiniteColimits {D A A' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [Category A] [Abelian A] [Category A'] [Abelian A'] (H : D ⥤ A) [H.IsHomological] (T : A ⥤ A') [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] : (H ⋙ T).IsHomological where
  exact _ t := (H.map_distinguished_exact _ t).map T

variable {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ}

section
variable {J C : Type*} [Category J] [Category C] [Preadditive C]

@[reducible] def restrictMod (P : ObjectProperty C) (F : J ⥤ GrMod 𝒜 C) (h : ∀ X a, P ((F.obj X).obj a)) : J ⥤ GrMod 𝒜 P.FullSubcategory where
  obj X :=
    { obj a := ⟨(F.obj X).obj a, h X a⟩
      act a b := .mk' (fun x => ObjectProperty.homMk ((F.obj X).act a b x)) fun _ _ => ObjectProperty.hom_ext _ (((F.obj X).act a b).map_add ..)
      act_of_ne m n := ObjectProperty.hom_ext _ ((F.obj X).act_of_ne m n)
      act_one a := ObjectProperty.hom_ext _ ((F.obj X).act_one a)
      act_mul c y m e := ObjectProperty.hom_ext _ ((F.obj X).act_mul c y m e) }
  map f := ⟨fun a => ObjectProperty.homMk ((F.map f).app a), fun _ _ _ => ObjectProperty.hom_ext _ ((F.map f).comm ..)⟩
  map_id X := GrMod.hom_ext fun a => ObjectProperty.hom_ext _ (GrMod.congr_app (F.map_id X) a)
  map_comp f g := GrMod.hom_ext fun a => ObjectProperty.hom_ext _ (GrMod.congr_app (F.map_comp f g) a)

@[reducible] def piMod {I : Type*} {C : I → Type*} [∀ i, Category (C i)] [∀ i, Abelian (C i)] (F : ∀ i, J ⥤ GrMod 𝒜 (C i)) : J ⥤ GrMod 𝒜 (∀ i, C i) where
  obj X :=
    { obj a i := ((F i).obj X).obj a
      act a b := .mk' (fun x i => ((F i).obj X).act a b x) fun _ _ => funext fun i => (((F i).obj X).act a b).map_add ..
      act_of_ne m n := funext fun i => ((F i).obj X).act_of_ne m n
      act_one a := funext fun i => ((F i).obj X).act_one a
      act_mul c y m e := funext fun i => ((F i).obj X).act_mul c y m e }
  map f := ⟨fun a i => ((F i).map f).app a, fun _ _ _ => funext fun i => ((F i).map f).comm ..⟩
  map_id X := GrMod.hom_ext fun a => funext fun i => GrMod.congr_app ((F i).map_id X) a
  map_comp f g := GrMod.hom_ext fun a => funext fun i => GrMod.congr_app ((F i).map_comp f g) a

end

variable [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] [BigLength R] (j : ℤ)

def sections : GradedComplex 𝒜 R ⥤ GrMod 𝒜 (Serre.Quot (BigLength.null R)) := 𝔸.cech R ⋙ HomologicalComplex.homologyFunctor _ _ j ⋙ mapCoefficientsFunctor 𝒜 (toQuot R)

def sectionsIso (a : G) : 𝔸.ComplexHypercohomology R a j ⋙ toQuot R ≅ sections 𝔸 R j ⋙ eval 𝒜 _ a :=
  isoWhiskerRight (G := 𝔸.ComplexHypercohomology R a j) (NatIso.ofComponents (G := 𝔸.cech R ⋙ 𝔸.ComplexHypercohomology R a j) (fun K => asIso ((𝔸.ComplexHypercohomology R a j).map ((𝔸.toCech R).app K)))
    (fun f => (whiskerRight (𝔸.toCech R) (𝔸.ComplexHypercohomology R a j)).naturality f) ≪≫
    (NatIso.ofComponents (F := 𝔸.cech R ⋙ PartCohomology 𝒜 R a j) (G := 𝔸.cech R ⋙ 𝔸.ComplexHypercohomology R a j)
      (fun K => asIso ((𝔸.toH R a j).app ((𝔸.cech R).obj K))) fun _ => (𝔸.toH R a j).naturality _).symm ≪≫
    isoWhiskerLeft (𝔸.cech R) (Serre.homologyIso (eval 𝒜 _ a) j)) (toQuot R)

variable {𝔸 R}

theorem isIso_sections {K L} (f : K ⟶ L) (h : weak 𝔸 R f) : IsIso ((sections 𝔸 R j).map f) := (GrMod.isIso_iff _).2 fun a => by
  have z := isZero_Qh_iff.1 ((𝔸.isTri_cone f).isIso_left.1 h)
  have t := HomotopyCategory.mappingCone_triangleh_distinguished f
  exact (NatIso.isIso_map_iff (sectionsIso 𝔸 R j a) f).1 <| @isIso_of_mono_of_epi _ _ _ _ _ _
    (((𝔸.H R a j ⋙ toQuot R).map_distinguished_exact _ (Pretriangulated.inv_rot_of_distTriang _ t)).mono_g
      (((Serre.isZero_q (BigLength.null R)).2 ((𝔸.null R).le_shift (-1 : ℤ) _ z a j)).eq_of_src ..))
    (((𝔸.H R a j ⋙ toQuot R).map_distinguished_exact _ t).epi_f (((Serre.isZero_q (BigLength.null R)).2 (z a j)).eq_of_tgt ..))

namespace Operation
variable (T : Operation 𝔸 R) (j : ℤ)

def rows : 𝔸.Large R ⥤ GrMod 𝒜 (Serre.Quot (BigLength.null R)) :=
  Localization.lift (W := Rational.weak 𝔸 R) (T.F ⋙ sections 𝔸 R j) (fun _ _ f h => isIso_sections j _ (T.weak f h)) (𝔸.Q R)

def rowsIso (a : G) : T.F ⋙ 𝔸.ComplexHypercohomology R a j ⋙ toQuot R ≅ 𝔸.Q R ⋙ T.rows j ⋙ eval 𝒜 _ a :=
  isoWhiskerLeft T.F (sectionsIso 𝔸 R j a) ≪≫ isoWhiskerRight (Localization.fac (T.F ⋙ sections 𝔸 R j) _ (𝔸.Q R)).symm (eval 𝒜 _ a)

instance : (T.rows j).Additive := ⟨GrMod.hom_ext fun a =>
  ((Localization.functor_additive_iff (𝔸.LargeLocalisation R) (𝔸.null R).trW (T.rows j ⋙ eval 𝒜 _ a)).2 <|
    have : (HomotopyCategory.quotient _ _ ⋙ 𝔸.LargeLocalisation R ⋙ T.rows j ⋙ eval 𝒜 _ a).Additive := additive_of_iso (T.rowsIso j a)
    additive_of_full_essSurj_comp (HomotopyCategory.quotient _ _) _).map_add⟩

theorem exact_rows {X Y Z : 𝔸.Large R} {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (a) : ((ShortComplex.mk f g t.zero).map (T.rows j ⋙ eval 𝒜 _ a)).Exact := by
  obtain ⟨S, s, ⟨e⟩⟩ := exists_splits t
  exact ShortComplex.exact_of_iso (S.mapNatIso (T.rowsIso j a) ≪≫ (T.rows j ⋙ eval 𝒜 _ a).mapShortComplex.mapIso e.symm) <|
    (𝔸.H R a j ⋙ toQuot R).map_distinguished_exact _
      ((HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).2 ⟨_, fun n => (T.splits s n).some, ⟨.refl _⟩⟩)

end Operation

variable (𝒜) in
abbrev Ordinary := List (Arrow (Mat_ (Deg 𝒜)))

namespace Ordinary
variable (V : Ordinary 𝒜) (j : ℤ) {X : 𝔸.Mod R} {K : GradedComplex 𝒜 R}

def apply (X : 𝔸.Mod R) : 𝔸.Mod R := V.foldl (fun X x => cone (((onMod 𝔸 R).map x.hom).app X)) X

variable (𝔸 R) in
def operation : Ordinary 𝒜 → Operation 𝔸 R
  | [] => .id
  | x :: V => (Operation.cone 𝔸 ((onModules 𝒜 R).map x.hom)).comp (operation V)

theorem apply_twist (g : G) (e : X.obj ≅ (𝔸.Q R).obj ((twistComplex 𝒜 R g).obj K)) :
    Nonempty ((V.apply X).obj ≅ (𝔸.Q R).obj ((twistComplex 𝒜 R g).obj ((V.operation 𝔸 R).F.obj K))) := by
  induction V generalizing X K with
  | nil => exact ⟨e⟩
  | cons x V ih =>
    refine ih (X := cone (((onMod 𝔸 R).map x.hom).app X)) (K := CochainComplex.mappingCone ((onComplex K).map x.hom)) (coneModel x.hom e ≪≫ ?_)
    have i := isoWhiskerRight (onComplexTwist K g) (𝔸.Q R) ≪≫ isoWhiskerLeft (onComplex K) (𝔸.twistQ R g).symm
    exact (𝔸.isTri_cone ((onComplex ((twistComplex 𝒜 R g).obj K)).map x.hom)).coneIso.symm ≪≫ (coneCongr (i.app _) (i.app _) (i.hom.naturality x.hom)).symm ≪≫
      ((𝔸.isTri_cone ((onComplex K).map x.hom)).map (𝔸.twist R g)).coneIso ≪≫ (𝔸.twistQ R g).app _

theorem serreQuotientLength_rows (X : 𝔸.Mod R) (a) : serreQuotientLength ((((V.operation 𝔸 R).rows j).obj X.obj).obj a) = (V.apply ((FinPart.map (𝔸.twist R a)).obj X)).obj.hl 0 j := by
  obtain ⟨e⟩ := V.apply_twist (X := (FinPart.map (𝔸.twist R a)).obj X) a ((Model.twist a).on X.obj.complexIso)
  rw [Large.cohomologyLength_congr₂ (e ≪≫ ((𝔸.twistQ R a).app _).symm), comp_obj, cohomologyLength_twist₂, zero_add]
  refine .trans ?_ (Large.cohomologyLength_Qh_obj ..).symm
  exact serreQuotientLength_congr (((V.operation 𝔸 R).rows j ⋙ eval 𝒜 _ a).mapIso X.obj.complexIso ≪≫ (((V.operation 𝔸 R).rowsIso j a).app _).symm)

variable (𝔸 R) in
abbrev spaces : 𝔸.Mod R ⥤ GrMod 𝒜 (Spaces R) :=
  restrictMod _ ((isFin _).ι ⋙ (V.operation 𝔸 R).rows j) fun X a => (V.serreQuotientLength_rows j X a).trans_ne (Large.cohomologyLength_ne_top₂ (V.apply _).2 0 j)

instance : (V.spaces 𝔸 R j).Additive :=
  ⟨GrMod.hom_ext fun a => ObjectProperty.hom_ext _ (GrMod.congr_app ((isFin _).ι ⋙ (V.operation 𝔸 R).rows j).map_add a)⟩

instance : (V.spaces 𝔸 R j).IsHomological where
  exact _ t := (GrMod.exact_iff _).2 fun a => (isFinite R).ι.reflects_exact_of_faithful _ ((V.operation 𝔸 R).exact_rows j (FinPart.isTri_iff.1 (isTri_of_mem t)) a)

end Ordinary

structure Explicit (τ : Stability (𝔸.Mod R)) where
  j : ℤ
  V : ℕ → Ordinary 𝒜
  w : ℕ → ℝ≥0
  tendsto (X : 𝔸.Mod R) : Tendsto (fun i => w i * (((V i).apply X).obj.hl 0 j).toReal) atTop (𝓝 (τ.rk 0 X))

namespace Explicit
variable {τ : Stability (𝔸.Mod R)} (E : Explicit τ)

abbrev term (i : ℕ) : 𝔸.Mod R ⥤ GrMod 𝒜 (Scaled (E.w i) (Spaces R)) := (E.V i).spaces 𝔸 R E.j ⋙ mapCoefficientsFunctor 𝒜 (toScaled _ _)

theorem tendsto_term (X a) : Tendsto (fun i => len (((E.term i).obj X).obj a)) (hyperfilter ℕ) (𝓝 (τ.rk 0 ((FinPart.map (𝔸.twist R a)).obj X))) :=
  ((E.tendsto _).mono_left Nat.hyperfilter_le_atTop).congr fun i => congrArg (E.w i * ENNReal.toReal ·) ((E.V i).serreQuotientLength_rows E.j X a).symm

def family : 𝔸.Mod R ⥤ GrMod 𝒜 (BddFamily (hyperfilter ℕ) fun i => Scaled (E.w i) (Spaces R)) :=
  restrictMod _ (piMod E.term) fun X a => isBdd_of_tendsto (E.tendsto_term X a)

instance : E.family.Additive := ⟨GrMod.hom_ext fun a => BddFamily.hom_ext fun i => GrMod.congr_app (E.term i).map_add a⟩

instance : E.family.IsHomological where
  exact _ t := (GrMod.exact_iff _).2 fun a => (BddFamily.exact_iff _).2 fun i => (GrMod.exact_iff _).1 ((E.term i).map_distinguished_exact _ t) a

abbrev limit : 𝔸.Mod R ⥤ GrMod 𝒜 (Limit (Spaces R) (hyperfilter ℕ) E.w) := E.family ⋙ mapCoefficientsFunctor 𝒜 (NullSerreQuotient.Q _)

theorem len_limit (X a) : len ((E.limit.obj X).obj a) = τ.rk 0 ((FinPart.map (𝔸.twist R a)).obj X) :=
  tendsto_nhds_unique ((E.family.obj X).obj a).tendsto_len (E.tendsto_term X a)

end Explicit
end FormsAsCovers.GenericFibreTheory.Rational
