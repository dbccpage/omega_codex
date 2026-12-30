import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.StableChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.DerivedLeftAdjoint
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {R R' A I : Type} [CommRing R] [CommRing R'] [CommGroup A] [SmallCategory I] (r : R →+* R') (χ : A →* R')

variable (I) in
def inflate : (I ⥤ ModuleCat.{0} R') ⥤ I × SingleObj A ⥤ ModuleCat.{0} R' where
  obj M :=
    { obj j := M.obj j.1
      map t := χ t.2 • M.map t.1
      map_id j := show χ 1 • M.map (𝟙 j.1) = _ by simp
      map_comp t u := by
        have (a b : A) : χ (b * a) • M.map (t.1 ≫ u.1) = (χ a • M.map t.1) ≫ (χ b • M.map u.1) := by simp [mul_smul]
        exact this t.2 u.2 }
  map f := { app j := f.app j.1 }

variable (I) in
def restrict : (I ⥤ ModuleCat.{0} R') ⥤ I × SingleObj A ⥤ ModuleCat.{0} R := inflate I χ ⋙ each _ (ModuleCat.restrictScalars r)

instance additive_restrict : (restrict I r χ).Additive := ⟨rfl⟩
instance limits_restrict : PreservesFiniteLimits (restrict I r χ) := preservesFiniteLimits_of_evaluation _ fun j =>
  comp_preservesFiniteLimits ((evaluation I _).obj j.1) (ModuleCat.restrictScalars.{0} r)
instance colimits_restrict : PreservesFiniteColimits (restrict I r χ) := preservesFiniteColimits_of_evaluation _ fun j =>
  comp_preservesFiniteColimits ((evaluation I _).obj j.1) (ModuleCat.restrictScalars.{0} r)

variable {r χ}

abbrev toRes {M : ModuleCat.{0} R} {N : ModuleCat.{0} R'} : (M →ₛₗ[r] N) ≃+ (M ⟶ (ModuleCat.restrictScalars r).obj N) :=
  ModuleCat.semilinearMapAddEquiv r M N

theorem isUniv_restrict {M : I × SingleObj A ⥤ ModuleCat.{0} R} {N : I ⥤ ModuleCat.{0} R'} (η : M ⟶ (restrict I r χ).obj N)
    (h : ∀ i, IsCo (fun (a : A) x => M.map (X := (i, .star A)) (Y := (i, .star A)) (𝟙 i, a) x) χ ((toRes (N := N.obj i)).symm (η.app (i, .star A)))) :
    IsUniv _ η := by
  let s {T} (f : M ⟶ (restrict I r χ).obj T) (i) : M.obj (i, .star A) →ₛₗ[r] T.obj i := toRes.symm (f.app (i, .star A))
  let m {i j} (t : i ⟶ j) (a : A) := M.map (X := (i, .star A)) (Y := (j, .star A)) (t, a)
  have nat {T} (f : M ⟶ (restrict I r χ).obj T) {i j} (t : i ⟶ j) (a x) : s f j (m t a x) = χ a • T.map t (s f i x) :=
    ConcreteCategory.congr_hom (f.naturality (X := (i, .star A)) (Y := (j, .star A)) (t, a)) x
  have nat₁ {T} (f : M ⟶ (restrict I r χ).obj T) {i j} (t : i ⟶ j) (x) : T.map t (s f i x) = s f j (m t 1 x) := by rw [nat, map_one, one_smul]
  have ext {i V} {a b : N.obj i ⟶ V} (e : ∀ x, a (s η i x) = b (s η i x)) : a = b := ConcreteCategory.hom_ext _ _ ((h i).ext a.hom b.hom e)
  refine fun T => ⟨fun g g' e => NatTrans.ext (funext fun i => ext fun x => congrArg (·.app (i, .star A) x) e), fun f => ?_⟩
  have ex (i) : ∃ g : N.obj i ⟶ T.obj i, ∀ x, g (s η i x) = s f i x := by
    obtain ⟨g, e⟩ := (h i).lift _ (s f i) fun a x => (nat f (𝟙 i) a x).trans (by rw [T.map_id]; rfl)
    exact ⟨ModuleCat.ofHom g, e⟩
  choose g hg using ex
  exact ⟨⟨g, fun i j t => ext fun x => by simp only [ConcreteCategory.comp_apply, hg, nat₁]⟩,
    NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ (hg j.1))⟩

def SMap.res {C : ModuleChainComplex R} {D : ModuleChainComplex R'} (u : SMap r C D) : C ⟶ ((ModuleCat.restrictScalars r).mapHomologicalComplex _).obj D :=
  ⟨fun n => toRes (u.f n), fun i j _ => ConcreteCategory.hom_ext _ _ (u.comm i j)⟩

theorem SMap.IsSemilinearQuasiIso.res {C : ModuleChainComplex R} {D : ModuleChainComplex R'} {u : SMap r C D} (h : u.IsSemilinearQuasiIso) : QuasiIso u.res :=
  (SMap.semilinear_quasiIso_of_iff _).1 ((SMap.semilinear_quasiIso_iff_cycles _).2 (u.semilinear_quasiIso_iff_cycles.1 h))

namespace Coinv
variable {𝒞 : Type*} [Category* 𝒞] {F : 𝒞 ⥤ ModuleChainComplex R} {G : (SingleObj A ⥤ 𝒞) ⥤ ModuleChainComplex R'} (π : Coinv r (ev A 𝒞 ⋙ F) G (actEnd F) χ)
  (X : I × SingleObj A ⥤ 𝒞)

def proj (i : I) : SMap r (F.obj (X.obj (i, .star A))) (((Functor.curry ⋙ each I G).obj X).obj i) := π.app ((Functor.curry.obj X).obj i)

theorem proj_map {i j : I} (t : i ⟶ j) (a : A) (n x) : (π.proj X j).f n ((F.map (X.map (X := (i, .star A)) (Y := (j, .star A)) (t, a))).f n x) =
    χ a • (((Functor.curry ⋙ each I G).obj X).map t).f n ((π.proj X i).f n x) := by
  have e : F.map (X.map (X := (i, .star A)) (Y := (j, .star A)) (t, a)) =
      (ev A 𝒞 ⋙ F).map ((Functor.curry.obj X).map t) ≫ (actEnd F a).app ((Functor.curry.obj X).obj j) :=
    (Bifunctor.diagonal' (X ⋙ F) i j t (.star A) (.star A) a).symm
  rw [e]
  exact ((π.isCo ((Functor.curry.obj X).obj j) n).act a _).trans (congrArg (χ a • ·) (π.nat ((Functor.curry.obj X).map t) n x).symm)

theorem exists_addEquiv (h : ∀ i, (π.app ((Functor.curry.obj X).obj i)).IsSemilinearQuasiIso) (n : ℕ) :
    ∃ e : ∀ i, (F ⋙ homologyFunctor _ _ n).obj (X.obj (i, .star _)) ≃+ (homologyDiagram ((Functor.curry ⋙ each I G).obj X) n).obj i,
      ∀ {i i' : I} (t : i ⟶ i') (a : A) x, e i' ((F ⋙ homologyFunctor _ _ n).map (X.map (X := (i, .star _)) (Y := (i', .star _)) (t, a)) x) =
        χ a • (homologyDiagram ((Functor.curry ⋙ each I G).obj X) n).map t (e i x) :=
  ⟨fun i => .ofBijective ((π.proj X i).hmg n).toAddMonoidHom (h i n), fun {i j} t a k => (Cls.of_class k).elim fun x c =>
    ((π.proj X j).cls (c.map _)).unique ((((π.proj X i).cls c).map _).smul _) (π.proj_map X t a n x)⟩

theorem exactAt {i : I} (h : (π.app ((Functor.curry.obj X).obj i)).IsSemilinearQuasiIso) {n : ℕ} (z : IsZero ((F ⋙ homologyFunctor _ _ n).obj (X.obj (i, .star _)))) :
    (((Functor.curry ⋙ each I G).obj X).obj i).ExactAt n := by
  rw [exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  exact @Function.Surjective.subsingleton _ _ _ (ModuleCat.subsingleton_of_isZero z) (h n).2

theorem exists_forget {J : Type} [SmallCategory J] (u : J ⥤ I) :
    ∃ α : ∀ X : I × SingleObj A ⥤ 𝒞, (each J F).obj ((u ⋙ Prod.sectL I (SingleObj.star A)) ⋙ X) ⟶
      (u ⋙ (Functor.curry ⋙ each I G).obj X) ⋙ (ModuleCat.restrictScalars r).mapHomologicalComplex _,
    (∀ X, (∀ i, (π.app ((Functor.curry.obj X).obj i)).IsSemilinearQuasiIso) → ∀ j, QuasiIso ((α X).app j)) ∧ ∀ {X Y} (f : X ⟶ Y),
      (each J F).map (Functor.whiskerLeft _ f) ≫ α Y = α X ≫ Functor.whiskerRight (Functor.whiskerLeft u ((Functor.curry ⋙ each I G).map f)) _ :=
  let β : ev A 𝒞 ⋙ F ⟶ G ⋙ (ModuleCat.restrictScalars r).mapHomologicalComplex _ :=
    ⟨fun X => (π.app X).res, fun _ _ f => hom_ext _ _ fun n => ConcreteCategory.hom_ext _ _ fun x => (π.nat f n x).symm⟩
  ⟨fun X => Functor.whiskerLeft (u ⋙ Functor.curry.obj X) β, fun _ h j => (h (u.obj j)).res,
    fun f => NatTrans.ext (funext fun j => β.naturality ((Functor.curry.map f).app (u.obj j)))⟩

def unitApp : (pack R _ _).obj (X ⋙ F) ⟶ ((restrict I r χ).mapHomologicalComplex _).obj ((pack R' I _).obj ((Functor.curry ⋙ each I G).obj X)) where
  f n := ⟨fun j => toRes ((π.proj X j.1).f n), fun _ _ t => ConcreteCategory.hom_ext _ _ (π.proj_map X t.1 t.2 n)⟩
  comm' a b _ := NatTrans.ext (funext fun j => (π.proj X j.1).res.comm a b)

variable (I) in
def unit : each _ F ⋙ pack R _ _ ⟶ ((Functor.curry ⋙ each I G) ⋙ pack R' I _) ⋙ (restrict I r χ).mapHomologicalComplex _ where
  app := π.unitApp
  naturality _ _ f := hom_ext _ _ fun n => NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    (π.nat ((Functor.curry.map f).app j.1) n x).symm)

theorem exists_unit (res : ∀ X : I × SingleObj A ⥤ 𝒞, ∃ (Y : _) (f : Y ⟶ X), (∀ j, QuasiIso (F.map (f.app j))) ∧
      ∀ n, Projective (((pack R _ _).obj (Y ⋙ F)).X n)) (hχ : Tr.Faithful χ) (hF : IsPerm F) :
    ∃ (U : D R' I ⥤ D R (I × SingleObj A)) (_ : U.CommShift ℤ) (η : each _ F ⋙ complexToDerived R _ ⟶ ((Functor.curry ⋙ each I G) ⋙ complexToDerived R' I) ⋙ U),
      U.IsTriangulated ∧ (∀ X T, Function.Bijective fun g : ((Functor.curry ⋙ each I G) ⋙ complexToDerived R' I).obj X ⟶ T => η.app X ≫ U.map g) ∧
      ∀ X, (∀ i, (π.app ((Functor.curry.obj X).obj i)).IsSemilinearQuasiIso) → IsIso (η.app X) := by
  obtain ⟨θ, h, k⟩ := exists_derivedUnit (restrict I r χ) (π.unit I)
    (fun X n => isUniv_restrict ((π.unitApp X).f n) fun i => π.isCo ((Functor.curry.obj X).obj i) n) fun X => by
      obtain ⟨Y, f, q, h⟩ := res X
      exact ⟨Y, f, (quasiIso_iff_evaluation _).2 q, (quasiIso_iff_evaluation _).2 fun i =>
        π.quasiIso hχ (hF.permAt _) (hF.permAt _) ((Functor.curry.map f).app i) (q _), h⟩
  exact ⟨(restrict I r χ).mapDerivedCategory, inferInstance, θ, inferInstance, h, fun X q => k X ((quasiIso_iff_evaluation _).2 fun j => (q j.1).res)⟩

end Coinv
end ArtinAllFields.GammaSpaceModel.Twist
