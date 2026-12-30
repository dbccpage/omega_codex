import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.FiniteLengthModules
import Mathlib.Algebra.Module.Shrink

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits RamanujanBound Rational

variable {R : Type} [Ring R] [BigLength R] {M N : ModuleCat.{0} R} {X : Serre.Quot (BigLength.null R)}

theorem toQuot_eq_zero {f : M ⟶ N} : (toQuot R).map f = 0 ↔ erank f = 0 := by
  rw [erank_eq_objectLength _ _ (Abelian.image.fac f)]
  exact ObjectProperty.SerreClassLocalization.map_eq_zero_iff (toQuot R) (BigLength.null R) f

def point (m : M) : (toQuot R).obj (.of R R) ⟶ (toQuot R).obj M := (toQuot R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))

@[reassoc] theorem point_map (m : M) (f : M ⟶ N) : point m ≫ (toQuot R).map f = point (f m) :=
  ((toQuot R).map_comp ..).symm.trans (congrArg _ (by ext; simp))

theorem point_add (m n : M) : point (m + n) = point m + point n := by
  rw [point, point, point, ← Functor.map_add]; congr 1; ext; simp
@[simp] theorem point_zero : point (0 : M) = 0 := by simpa using point_add (0 : M) 0
@[reassoc] theorem point_point (r : R) (m : M) : point (M := .of R R) r ≫ point m = point (r • m) := point_map ..

theorem null_of_points {W : Submodule R M} (h : ∀ m ∈ W, point m = 0) : moduleLength R W = 0 := nonpos_iff_eq_zero.1 <|
  (moduleLength_mono fun m k => Submodule.mem_iSup_of_mem (p := fun m : W => (LinearMap.toSpanSingleton R M m).range) ⟨m, k⟩ ⟨1, one_smul ..⟩).trans
    ((moduleLength_iSup_le _).trans_eq (ENNReal.tsum_eq_zero.2 fun m => toQuot_eq_zero.1 (h m m.2)))

theorem point_ext {g h : (toQuot R).obj M ⟶ X} (e : ∀ m : M, point m ≫ g = point m ≫ h) : g = h := by
  obtain ⟨N, rfl⟩ := toQuot_surjective X
  obtain ⟨Z, f, s, _, k⟩ := exists_fraction (g - h)
  refine sub_eq_zero.1 (zero_of_comp_mono ((toQuot R).map s) (k.trans (toQuot_eq_zero.2 (null_of_points ?_))))
  rintro _ ⟨m, rfl⟩
  exact (point_map m f).symm.trans (by rw [← k, ← Category.assoc, Preadditive.comp_sub, e, sub_self, zero_comp])

theorem exists_cover (φ : (toQuot R).obj M ⟶ (toQuot R).obj N) :
    ∃ (Z : _) (s : Z ⟶ M) (f : Z ⟶ N), IsIso ((toQuot R).map s) ∧ ∀ z : Z, point (s z) ≫ φ = point (f z) := by
  obtain ⟨ψ, rfl⟩ := Localization.exists_rightFraction (toQuot R) (BigLength.null R).isoModSerre φ
  exact ⟨_, ψ.s, ψ.f, Localization.inverts (toQuot R) _ _ ψ.hs, fun z => by rw [← point_map_assoc, ψ.map_s_comp_map, point_map]⟩

instance : Small.{0} ((toQuot R).obj M ⟶ X) := by
  obtain ⟨N, rfl⟩ := toQuot_surjective X
  refine small_of_injective (f := fun φ (m : M) (n : N) => point m ≫ φ = point n) fun φ ψ e => ?_
  obtain ⟨Z, s, f, _, h⟩ := exists_cover φ
  exact (cancel_epi ((toQuot R).map s)).1 (point_ext fun z => by rw [point_map_assoc, point_map_assoc, h, (congrFun₂ e _ _).mp (h z)])

scoped instance : Module R ((toQuot R).obj (.of R R) ⟶ X) where
  smul r φ := point (M := .of R R) r ≫ φ
  one_smul φ := (((toQuot R).congr_map (by ext; simp)).trans ((toQuot R).map_id _) =≫ φ).trans (Category.id_comp φ)
  mul_smul r s φ := (point_point_assoc (M := .of R R) r s φ).symm
  smul_zero _ := comp_zero
  smul_add _ _ _ := Preadditive.comp_add ..
  add_smul r s φ := (point_add (M := .of R R) r s =≫ φ).trans (Preadditive.add_comp ..)
  zero_smul φ := (point_zero (M := .of R R) =≫ φ).trans zero_comp

def after {Y} (f : X ⟶ Y) : ((toQuot R).obj (.of R R) ⟶ X) →ₗ[R] ((toQuot R).obj (.of R R) ⟶ Y) :=
  ⟨⟨(· ≫ f), fun _ _ => Preadditive.add_comp ..⟩, fun _ _ => Category.assoc ..⟩

variable (R) in
@[reducible] def points : Serre.Quot (BigLength.null R) ⥤ ModuleCat.{0} R where
  obj X := .of R (Shrink.{0} ((toQuot R).obj (.of R R) ⟶ X))
  map f := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ after f ∘ₗ (Shrink.linearEquiv R _).toLinearMap)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp [after])
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp [after])

instance : (points R).Additive := ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => by simp [after])⟩

def toPoints : 𝟭 _ ⟶ toQuot R ⋙ points R where
  app M := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ ⟨⟨point (M := M), point_add⟩, fun r m => (point_point r m).symm⟩)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun m => by simp [after, point_map])

theorem toPoints_apply (m : M) : Shrink.linearEquiv R _ (toPoints.app M m) = point m := LinearEquiv.apply_symm_apply ..

theorem exists_dense (x : (points R).obj ((toQuot R).obj M)) :
    ∃ (Z : _) (s : Z ⟶ .of R R) (f : Z ⟶ M), IsIso ((toQuot R).map s) ∧ ∀ z : Z, point (s z) ≫ Shrink.linearEquiv R _ x = point (f z) ∧
      point (s z) ≫ point x = point (toPoints.app M (f z)) := by
  obtain ⟨Z, s, f, i, h⟩ := exists_cover (Shrink.linearEquiv R _ x)
  exact ⟨Z, s, f, i, fun z => ⟨h z, (point_point ..).trans (congrArg _ ((Shrink.linearEquiv R _).injective
    (((Shrink.linearEquiv R _).map_smul ..).trans ((h z).trans (toPoints_apply _).symm))))⟩⟩

theorem point_eq (x : (points R).obj ((toQuot R).obj M)) : point x = Shrink.linearEquiv R _ x ≫ (toQuot R).map (toPoints.app M) := by
  obtain ⟨Z, s, f, _, h⟩ := exists_dense x
  exact (cancel_epi ((toQuot R).map s)).1 (point_ext fun z => by rw [point_map_assoc, point_map_assoc, (h z).2, reassoc_of% (h z).1]; exact (point_map ..).symm)

instance : IsIso ((toQuot R).map (toPoints.app M)) := @isIso_of_mono_of_epi _ _ _ _ _ _
  (((ShortComplex.exact_kernel (toPoints.app M)).map (toQuot R)).mono_g <| point_ext fun z => (point_map z (kernel.ι (toPoints.app M))).trans <|
    (toPoints_apply (M := M) _).symm.trans ((congrArg _ congr($(kernel.condition (toPoints.app M)) z)).trans ((LinearEquiv.map_zero _).trans comp_zero.symm)))
  ⟨fun g h e => point_ext fun x => by rw [point_eq (M := M) x, Category.assoc, Category.assoc, e]⟩

variable {V : Type*} [Category V] [Abelian V] (T : V ⥤ Spaces R)

def lifted : V ⥤ ModuleCat.{0} R := T ⋙ (isFinite R).ι ⋙ points R

instance [T.Additive] : (lifted T).Additive := by unfold lifted; infer_instance

def liftedIso : T ⋙ (isFinite R).ι ≅ lifted T ⋙ toQuot R := Functor.isoWhiskerLeft (T ⋙ (isFinite R).ι) <|
  Localization.liftNatIso (toQuot R) (BigLength.null R).isoModSerre (toQuot R ⋙ 𝟭 _) (toQuot R ⋙ points R ⋙ toQuot R) (𝟭 _) (points R ⋙ toQuot R)
    (NatIso.ofComponents (fun M => asIso ((toQuot R).map (toPoints.app M))) fun f => (Functor.whiskerRight toPoints (toQuot R)).naturality f)

omit [Abelian V] in
theorem eq_zero_of_point {A : V} {x : (lifted T).obj A} (h : point x = 0) : x = 0 := by
  suffices ∀ X (x : (points R).obj X), point x = 0 → x = 0 from this _ x h
  exact toQuot_surjective.forall.2 fun M x h =>
    (Shrink.linearEquiv R _).map_eq_zero_iff.1 (zero_of_comp_mono ((toQuot R).map (toPoints.app M)) ((point_eq x).symm.trans h))

variable [PreservesFiniteLimits T] [PreservesFiniteColimits T]

instance : (lifted T).PreservesMonomorphisms := ⟨fun f _ => (ModuleCat.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 fun x z =>
  have := Functor.PreservesMonomorphisms.of_iso (liftedIso T)
  eq_zero_of_point T (zero_of_comp_mono ((lifted T ⋙ toQuot R).map f) ((point_map ..).trans ((congrArg point z).trans point_zero)))⟩

variable [SemiLength V] [Scales T 1]

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
theorem elength_lifted_obj (A : V) : elen ((lifted T).obj A) = .ofReal (len A) := by
  rw [← one_mul (len A), ← len_obj T]
  exact (serreQuotientLength_congr ((liftedIso T).app A)).symm.trans (ENNReal.ofReal_toReal (T.obj A).2).symm

theorem erank_lifted {A B : V} (f : A ⟶ B) : erank ((lifted T).map f) = .ofReal (rank f) := by
  have := Functor.PreservesEpimorphisms.of_iso (liftedIso T)
  let p := (lifted T).map (factorThruImage f)
  have z : erank (ModuleCat.ofHom p.hom.range.mkQ) = 0 := toQuot_eq_zero.1 <| zero_of_epi_comp ((lifted T ⋙ toQuot R).map (factorThruImage f)) <|
    ((toQuot R).map_comp ..).symm.trans (((toQuot R).congr_map (ModuleCat.hom_ext p.hom.range_mkQ_comp)).trans ((toQuot R).map_zero ..))
  rw [imageLength_of_epi] at z
  conv_lhs => rw [← image.fac f, Functor.map_comp, imageLength_comp_mono]
  exact ((elength_lifted_obj T (image f)).symm.trans ((moduleLength_eq_add_quotient p.hom.range).trans ((congrArg _ z).trans (add_zero _)))).symm

end FormsAsCovers.GenericFibreTheory.Bands
