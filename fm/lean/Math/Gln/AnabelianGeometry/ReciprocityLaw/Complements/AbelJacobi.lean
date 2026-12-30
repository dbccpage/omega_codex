import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Albanese
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.ConstantExtension
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Descent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open AbelianCuspForms (AbelianVariety specAlong)
open Jacobians ProPGrothendieck.FW

namespace WithoutPoint
open WithPoint

variable {K L k F₀ F : Type} [Field K] [Field L] [Field k] [Field F₀] [Field F] [Algebra K L]

section points
variable {Z : Over (Spec (.of K))} {Z' : Over (Spec (.of L))} {p : Z'.left ⟶ Z.left}
  (hp : IsPullback p Z'.hom Z.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  (R : Type) [Field R] [Algebra K R] [Algebra L R] [IsScalarTower K L R]

def pointEquiv : (specAlong (algebraMap L R) ⟶ Z') ≃ (specAlong (algebraMap K R) ⟶ Z) where
  toFun x := Over.homMk (x.left ≫ p) (((Category.assoc ..).trans (x.left ≫= hp.w)).trans
    ((Over.w_assoc x _).trans (Over.w (specHom (IsScalarTower.toAlgHom K L R)))))
  invFun x := Over.homMk (hp.lift x.left (Spec.map (CommRingCat.ofHom (algebraMap L R)))
    ((Over.w x).trans (Over.w (specHom (IsScalarTower.toAlgHom K L R))).symm)) (hp.lift_snd ..)
  left_inv x := Over.OverMorphism.ext
    (hp.hom_ext (hp.lift_fst ..) ((hp.lift_snd ..).trans (Over.w x).symm))
  right_inv _ := Over.OverMorphism.ext (hp.lift_fst ..)

end points

variable [Algebra K k] [Algebra K F] [Algebra k F] [IsScalarTower K k F]

section jacobian
variable {J : AbelianVariety K} {J' : AbelianVariety L} {q : J'.X.left ⟶ J.X.left}
  (hq : IsPullback q J'.X.hom J.X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  (hm : LiesOverMap q q μ[J'.X] μ[J.X])

def pointMulEquiv (R : Type) [Field R] [Algebra K R] [Algebra L R] [IsScalarTower K L R] :
    Point J' R ≃* Point J R :=
  ⟨pointEquiv hq R, fun x y => Over.OverMorphism.ext
    (hm _ _ _ x y (pointEquiv hq R x) (pointEquiv hq R y) rfl rfl).symm⟩

variable [Algebra L k] [Algebra L F] [IsScalarTower K L k] [IsScalarTower K L F]
  [IsScalarTower L k F]

theorem isJacobian_descend {α : Point J' F} {a : Pl k F → Point J' k} (h : IsJacobian J' α a) :
    IsJacobian J (pointMulEquiv hq hm F α) fun V => pointMulEquiv hq hm k (a V) := by
  have hD (D : Pl k F →₀ ℤ) : (D.prod fun V n => pointMulEquiv hq hm k (a V) ^ n) =
      pointMulEquiv hq hm k (D.prod fun V n => a V ^ n) := by
    simp only [map_finsuppProd, map_zpow]
  refine ⟨fun V => ?_, fun D => ?_, (pointMulEquiv hq hm k).surjective.forall.2 fun y => ?_,
    fun Ω _ _ _ _ _ => ?_⟩
  · obtain ⟨z, r, hr, hx, hy⟩ := h.value V
    exact ⟨z ≫ q, r, hr, (Category.assoc ..).symm.trans (hx =≫ q),
      (Category.assoc ..).symm.trans (hy =≫ q)⟩
  · rw [h.abel, hD, MulEquiv.map_eq_one_iff]
  · simpa only [hD, MulEquiv.apply_eq_iff_eq] using h.jacobi y
  · let : Algebra L Ω := ((algebraMap k Ω).comp (algebraMap L k)).toAlgebra
    have : IsScalarTower L k Ω := .of_algebraMap_eq' rfl
    have : IsScalarTower K L Ω := .to₁₂₄ K L k Ω
    rw [eq_top_iff, ← Subgroup.map_top_of_surjective (pointMulEquiv hq hm Ω).toMonoidHom
      (MulEquiv.surjective _), ← h.generates Ω, MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨_, ⟨y, rfl⟩ | ⟨e, rfl⟩, rfl⟩
    · exact .inl ⟨pointMulEquiv hq hm k y, Over.OverMorphism.ext (Category.assoc ..).symm⟩
    · exact .inr ⟨e, Over.OverMorphism.ext (Category.assoc ..).symm⟩

theorem specHom_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra K R] [Algebra K S]
    [Algebra K T] (g : S →ₐ[K] T) (f : R →ₐ[K] S) : specHom g ≫ specHom f = specHom (g.comp f) :=
  Over.OverMorphism.ext (Spec.map_comp ..).symm

theorem exists_translation {C : Over (Spec (.of K))} {C' : Over (Spec (.of L))}
    {p : C'.left ⟶ C.left}
    (hp : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {j : C' ⟶ J'.X} {δ : C ⊗ C ⟶ J.X} (hδ : LiesOverMap p q (difference j) δ)
    (x : specAlong (algebraMap L F) ⟶ C') (y : specAlong (algebraMap K k) ⟶ C) (g : k →ₐ[K] k)
    (s : F →ₐ[K] F) (hs : ∀ c, s (algebraMap k F c) = algebraMap k F (g c))
    (hx : specHom s ≫ pointEquiv hp F x = pointEquiv hp F x) :
    ∃ c, mapPoint J s (pointMulEquiv hq hm F (x ≫ j)) =
      pointMulEquiv hq hm F (x ≫ j) * mapPoint J (IsScalarTower.toAlgHom K k F) c := by
  let i := IsScalarTower.toAlgHom K k F
  have hi : s.comp i = i.comp g := AlgHom.ext hs
  have key (z) : ∃ c, lift (pointEquiv hp F x) (specHom i ≫ z) ≫ δ =
      pointMulEquiv hq hm F (x ≫ j) / mapPoint J i c := by
    obtain ⟨z, rfl⟩ := (pointEquiv hp k).surjective z
    let w := specHom (IsScalarTower.toAlgHom L k F) ≫ z
    refine ⟨pointMulEquiv hq hm k (z ≫ j), ?_⟩
    rw [show mapPoint J i (pointMulEquiv hq hm k (z ≫ j)) = pointMulEquiv hq hm F (w ≫ j) from
      Over.OverMorphism.ext rfl, ← map_div, ← lift_difference]
    exact Over.OverMorphism.ext (hδ _ _ _ x w _ _ rfl (Category.assoc ..).symm)
  obtain ⟨c, hc⟩ := key y
  obtain ⟨d, hd⟩ := key (specHom g ≫ y)
  have : mapPoint J s (lift (pointEquiv hp F x) (specHom i ≫ y) ≫ δ) =
      lift (pointEquiv hp F x) (specHom i ≫ specHom g ≫ y) ≫ δ := by
    simp only [mapPoint, MonoidHom.mk'_apply, ← Category.assoc, comp_lift, hx, specHom_comp, hi]
  rw [hc, hd, map_div, Hom.mapPoint_mapPoint, hi, ← Hom.mapPoint_mapPoint, div_eq_iff_eq_mul] at this
  exact ⟨mapPoint J g c / d, by rw [this, map_div, mul_comm_div]⟩

end jacobian

variable [Algebra K F₀]

variable (L) in
theorem exists_baseChange (F₁ : Type) [Field F₁] [Algebra K F₁] [Algebra L F₁] [Algebra F₀ F₁]
    [IsScalarTower K L F₁] [IsScalarTower K F₀ F₁] [Algebra.IsPushout K L F₀ F₁] (C : SmoothCurve K)
    [IsProper C.X.hom] (x : specAlong (algebraMap K F₀) ⟶ C.X) (hx : IsPreimmersion x.left)
    (hd : IsDominant x.left) :
    ∃ (C' : SmoothCurve L) (p : C'.X.left ⟶ C.X.left)
      (hp : IsPullback p C'.X.hom C.X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
      (x' : specAlong (algebraMap L F₁) ⟶ C'.X), IsProper C'.X.hom ∧ IsPreimmersion x'.left ∧
      IsDominant x'.left ∧ pointEquiv hp F₁ x' = specHom (IsScalarTower.toAlgHom K F₀ F₁) ≫ x := by
  obtain ⟨Z, p, hp⟩ : ∃ (Z : Over (Spec (.of L))) (p : Z.left ⟶ C.X.left),
      IsPullback p Z.hom C.X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    ⟨.mk (Limits.pullback.snd _ _), _, .of_hasPullback _ _⟩
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := 1)
  have : SmoothOfRelativeDimension 1 Z.hom := MorphismProperty.of_isPullback hp C.smooth
  have : GeometricallyConnected Z.hom := MorphismProperty.of_isPullback hp C.connected
  have hZ : IsProper Z.hom := MorphismProperty.of_isPullback hp ‹_›
  have : UniversallyOpen p := MorphismProperty.of_isPullback hp.flip inferInstance
  obtain ⟨x', hx'⟩ := (pointEquiv hp F₁).surjective (specHom (IsScalarTower.toAlgHom K F₀ F₁) ≫ x)
  have h : IsPullback (specHom (IsScalarTower.toAlgHom K F₀ F₁)).left x'.left x.left p := by
    refine .of_bot ?_ (congrArg (·.left) hx'.symm) hp
    rw [Over.w x', Over.w x]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout K L F₀ F₁)).flip
  refine ⟨⟨Z⟩, p, hp, x', hZ, MorphismProperty.of_isPullback h hx,
    ⟨(Dense.preimage x.left.denseRange p.isOpenMap).mono ?_⟩, hx'⟩
  rintro z ⟨y, hy⟩
  exact (Scheme.exists_preimage_of_isPullback h y z hy).imp fun _ => And.right

variable [Algebra F₀ F] [IsScalarTower K F₀ F] [Algebra.IsPushout K k F₀ F]

open IntermediateField TensorProduct in
variable (k) in
theorem exists_isPushout [Algebra.IsAlgebraic K L] [Algebra L k] [Algebra L F] [IsScalarTower K L k]
    [IsScalarTower K L F] [IsScalarTower L k F] {S : Set F₀} (hS : adjoin K S = ⊤)
    (F₁ : IntermediateField L F) (h₁ : F₁ = adjoin L (algebraMap F₀ F '' S)) :
    ∃ (_ : Algebra F₀ F₁) (_ : IsScalarTower K F₀ F₁), Algebra.IsPushout K L F₀ F₁ ∧
      ∀ z, (algebraMap F₀ F₁ z : F) = algebraMap F₀ F z := by
  have hle : adjoin K S ≤ (F₁.restrictScalars K).comap (IsScalarTower.toAlgHom K F₀ F) :=
    adjoin_le_iff.2 fun x hx => h₁.ge (subset_adjoin L _ ⟨x, hx, rfl⟩)
  let i : F₀ →ₐ[K] F₁ := ⟨(algebraMap F₀ F).codRestrict F₁ fun _ => hle (hS.ge trivial),
    fun c => Subtype.ext (IsScalarTower.algebraMap_apply K F₀ F c).symm⟩
  let ψ : L ⊗[K] F₀ →ₐ[L] F₁ := Algebra.TensorProduct.lift (Algebra.ofId L F₁) i fun _ _ => .all _ _
  have hψ (z) : (ψ z : F) =
      Algebra.IsPushout.equiv K k F₀ F ((IsScalarTower.toAlgHom K L k).toLinearMap.rTensor F₀ z) := by
    obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
    simp [ψ, Algebra.IsPushout.equiv_tmul, show ∀ z, (i z : F) = algebraMap F₀ F z from fun _ => rfl,
      ← IsScalarTower.algebraMap_apply]
  have hinj : Function.Injective ψ := fun x y h =>
    Module.Flat.rTensor_preserves_injective_linearMap (IsScalarTower.toAlgHom K L k).toLinearMap
      (algebraMap L k).injective ((Algebra.IsPushout.equiv K k F₀ F).injective (by rw [← hψ, ← hψ, h]))
  have hsurj : Function.Surjective ψ := fun z => by
    have := hinj.isDomain
    let := (Algebra.TensorProduct.isField_of_isAlgebraic K L F₀ (.inl ‹_›)).toField
    have : F₁ ≤ (F₁.val.comp ψ).fieldRange := h₁.le.trans <| adjoin_le_iff.2 <| by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨1 ⊗ₜ x, show (ψ _ : F) = i x by simp [ψ]⟩
    exact Exists.imp (fun _ => Subtype.ext) (this z.2)
  let := i.toAlgebra
  exact ⟨_, .of_algHom i, ⟨.of_equiv (.ofBijective ψ.toLinearMap ⟨hinj, hsurj⟩) fun x =>
    show ψ _ = i x by simp [ψ]⟩, fun _ => rfl⟩

variable (K k F₀ F) in
theorem exists_rationalPlace [NumberField K] [IsAlgClosure K k] (hF₀ : Fn K F₀) (hF : Fn k F) :
    ∃ (L F₁ : Type) (_ : Field L) (_ : Field F₁) (_ : Algebra K L) (_ : Algebra L k) (_ : Algebra L F)
      (_ : Algebra K F₁) (_ : Algebra L F₁) (_ : Algebra F₀ F₁) (_ : Algebra F₁ F)
      (_ : IsScalarTower K L k) (_ : IsScalarTower L k F) (_ : IsScalarTower K L F₁)
      (_ : IsScalarTower K F₀ F₁) (_ : IsScalarTower L F₁ F), IsScalarTower F₀ F₁ F ∧
      FiniteDimensional K L ∧ IsGalois K L ∧ Algebra.IsPushout K L F₀ F₁ ∧
      Algebra.IsPushout L k F₁ F ∧ Fn L F₁ ∧
      ∃ V : Pl L F₁, ∀ z ∈ V.1, ∃ c : L, V.1.valuation (z - algebraMap L F₁ c) < 1 := by
  classical
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have : IsAlgClosure ℚ k := ⟨inferInstance, .trans ℚ K k⟩
  obtain ⟨S, hS⟩ := hF₀.1
  obtain ⟨T, hT⟩ := Jacobians.descent k F (S.image (algebraMap F₀ F))
    (by simpa using ConstantExtension.adjoin_image_eq_top k F hS) hF.2
  obtain ⟨L, _, _, _, _, hfin, hgal, hL⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
      (_ : Algebra L k), IsScalarTower K L k ∧ FiniteDimensional K L ∧ IsGalois K L ∧
      ↑T ⊆ Set.range (algebraMap L k) :=
    ⟨(FiniteGaloisIntermediateField.adjoin K (T : Set k)).toIntermediateField, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun c hc => ⟨⟨c, FiniteGaloisIntermediateField.subset_adjoin K _ hc⟩, rfl⟩⟩
  let : Algebra L F := ((algebraMap k F).comp (algebraMap L k)).toAlgebra
  have : IsScalarTower L k F := .of_algebraMap_eq' rfl
  have : IsScalarTower K L F := .to₁₂₄ K L k F
  obtain ⟨F₁, h₁⟩ : ∃ F₁, F₁ = IntermediateField.adjoin L (algebraMap F₀ F '' S) := ⟨_, rfl⟩
  obtain ⟨hk, hF₁, hV, -⟩ := hT L F₁ hL (by simpa using h₁)
  obtain ⟨_, _, h, hi⟩ := exists_isPushout k hS F₁ h₁
  exact ⟨L, F₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun z => (hi z).symm, hfin, hgal, h,
    hk, hF₁, hV⟩

end WithoutPoint

open WithPoint WithoutPoint in
theorem abelJacobi_of (jacobian : JacobianExists) (rigid : Rigidity) (albanese : AlbaneseDescent)
    (curves : ∀ (k : Type) [Field k] [CharZero k], CurvesOver k) : AbelJacobi := by
  intro K k F₀ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ C _ x hx hd hF₀ hF
  obtain ⟨L, F₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF₁, V, hV⟩ :=
    exists_rationalPlace K k F₀ F hF₀ hF
  have : IsScalarTower K L F := .to₁₂₄ K L k F
  have : IsScalarTower K F₁ F := .to₁₃₄ K L F₁ F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsAlgClosure L k := ⟨IsAlgClosure.isAlgClosed K, .tower_top (K := K) L⟩
  obtain ⟨C', p, hp, x', hC', hx', hd', he⟩ := exists_baseChange L F₁ C x hx hd
  obtain ⟨J', j, a, hj, ha⟩ :=
    exists_isAlbanese jacobian rigid (curves L) C' hC' x' hx' hd' hF₁ hF V hV
  obtain ⟨J, δ, q, hJ, hq, hm, hδ⟩ := albanese K L C.X C'.X p J' _ hp hj
  obtain ⟨x₀⟩ := nonempty_rationalPoint hC' x' V hV
  refine ⟨J, _, _, ⟨δ, hJ⟩, isJacobian_descend hq hm ha, fun g s hs h₀ => ?_⟩
  refine exists_translation hq hm hp hδ _ (pointEquiv hp k (toUnit _ ≫ x₀)) g.toAlgHom s.toAlgHom hs ?_
  have h : pointEquiv hp F (specHom (IsScalarTower.toAlgHom L F₁ F) ≫ x') =
      specHom (IsScalarTower.toAlgHom K F₁ F) ≫ pointEquiv hp F₁ x' :=
    Over.OverMorphism.ext (Category.assoc ..)
  simp only [h, he, ← Category.assoc, specHom_comp]
  refine congrArg (specHom · ≫ x) (AlgHom.ext fun z => ?_)
  simp [← IsScalarTower.algebraMap_apply, h₀]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
