import Gln.AnabelianGeometry.ReciprocityLaw.Complements.JacobianStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Hom
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Values
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.FieldOfCurve
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelIntegral

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.WithPoint
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open AbelianCuspForms (AbelianVariety specAlong)
open Jacobians ProPGrothendieck.FW

variable {K k F₀ F : Type} [Field K] [Field k] [Field F₀] [Field F] [Algebra K F₀]

theorem isIntegral (C : SmoothCurve K) : IsIntegral C.X.left :=
  have := GeometricallyConnected.connectedSpace_of_subsingleton C.X.hom
  SectionsAndComplements.SchemesToFields.isIntegral_of_smooth

theorem geometricallyIntegral [CharZero K] (C : SmoothCurve K) : GeometricallyIntegral C.X.hom := by
  obtain ⟨D, ⟨G⟩⟩ := Schemes.fieldOfCurve K C.X C.isSmoothCurve
  have := isIntegral C
  have := G.isDominant
  exact Schemes.Model.geometricallyIntegral_of_isDominant D.constants _ G.1 G.comp_hom

theorem bijective_comp [CharZero K] (curves : CurvesOver K) (C : SmoothCurve K)
    (x : specAlong (algebraMap K F₀) ⟶ C.X) (hp : IsPreimmersion x.left) (hd : IsDominant x.left)
    (A : AbelianVariety K) : Function.Bijective fun g : C.X ⟶ A.X => x ≫ g := by
  have := isIntegral C
  refine ⟨fun f g h => Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated A.X.hom
    ((Over.w f).trans (Over.w g).symm) x.left (congrArg (·.left) h)), fun β => ?_⟩
  obtain ⟨D, ⟨G⟩⟩ := Schemes.fieldOfCurve K C.X C.isSmoothCurve
  obtain ⟨i, hi⟩ : ∃ i : Spec (.of D.F) ≅ (specAlong (algebraMap K F₀)).left,
      i.hom ≫ x.left = G.1 := by
    obtain ⟨e, he⟩ := @Schemes.Compare.exists_functionField_equiv F₀ _ _ _ x.left hp hd
    obtain ⟨e', he'⟩ :=
      @Schemes.Compare.exists_functionField_equiv D.F _ _ _ G.1 G.isPreimmersion G.isDominant
    refine ⟨Scheme.Spec.mapIso (e.symm.trans e').toCommRingCatIso.op, ?_⟩
    rw [← he, ← he']
    refine (specMap_comp_specMap (e.symm.trans e').toRingHom e.toRingHom _).trans ?_
    congr 3
    ext
    simp
  obtain ⟨g, hg⟩ := curves.extend C D G A.X (i.hom ≫ β.left)
    (by rw [← hi, Category.assoc, Category.assoc, Over.w, Over.w])
  rw [← hi, Category.assoc, cancel_epi] at hg
  exact ⟨g, Over.OverMorphism.ext hg⟩

theorem nonempty_rationalPoint {Z : Over (Spec (.of K))} (hZ : IsProper Z.hom)
    (x : specAlong (algebraMap K F₀) ⟶ Z) (V : Pl K F₀)
    (hV : ∀ z ∈ V.1, ∃ c : K, V.1.valuation (z - algebraMap K F₀ c) < 1) : Nonempty (𝟙_ _ ⟶ Z) := by
  let i : K →+* V.1 := (algebraMap K F₀).codRestrict V.1 V.2.1
  let e : K ≃+* IsLocalRing.ResidueField V.1 := .ofBijective ((IsLocalRing.residue V.1).comp i)
    ⟨RingHom.injective _, IsLocalRing.residue_surjective.forall.2 fun z => (hV z z.2).imp
      fun c hc => (Ideal.Quotient.eq.2 ((V.1.valuation_lt_one_iff (z - i c)).2 hc)).symm⟩
  rw [IsProper.eq_valuativeCriterion] at hZ
  obtain ⟨l, hl⟩ : ∃ l : Spec (.of V.1) ⟶ Z.left, l ≫ Z.hom = Spec.map (CommRingCat.ofHom i) := by
    obtain ⟨⟨l⟩, -⟩ := hZ.1.1.1 ⟨V.1, F₀, x.left, Spec.map (CommRingCat.ofHom i),
      ⟨(Over.w x).trans (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom V.1.subtype))⟩⟩
    exact ⟨l.l, l.fac_right⟩
  let r := e.symm.toRingHom.comp (IsLocalRing.residue V.1)
  have h : (Spec.map (CommRingCat.ofHom r) ≫ l) ≫ Z.hom = 𝟙 _ := by
    rw [Category.assoc, hl, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg _ (CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply))
  exact ⟨Over.homMk _ h⟩

def difference {C : Over (Spec (.of K))} {A : AbelianVariety K} (j : C ⟶ A.X) : C ⊗ C ⟶ A.X :=
  (fst C C ≫ j) / (snd C C ≫ j)

theorem lift_difference {T C : Over (Spec (.of K))} {A : AbelianVariety K} (j : C ⟶ A.X)
    (x y : T ⟶ C) : lift x y ≫ difference j = (x ≫ j) / (y ≫ j) := by
  rw [difference, GrpObj.comp_div, lift_fst_assoc, lift_snd_assoc]

theorem mapPoint_comp {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {A B : AbelianVariety K} (e : R →ₐ[K] S) (y : Point A R) (f : A.X ⟶ B.X) :
    mapPoint A e y ≫ f = mapPoint B e (y ≫ f) := Category.assoc ..

variable [Algebra K k] [IsAlgClosure K k] [Algebra K F] [Algebra k F] [IsScalarTower K k F]

theorem hom_ext {J A : AbelianVariety K} {α : Point J F} {a : Pl k F → Point J k} (hF : Fn k F)
    (hJ : IsJacobian J α a) (c : Point J k) {f g : J.X ⟶ A.X} [IsMonHom f] [IsMonHom g]
    (h : (α / mapPoint J (IsScalarTower.toAlgHom K k F) c) ≫ f =
      (α / mapPoint J (IsScalarTower.toAlgHom K k F) c) ≫ g) : f = g := by
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  let H (T) : Subgroup (T ⟶ J.X) := (IsMonHom.monoidHom f T).eqLocus (IsMonHom.monoidHom g T)
  have hH {T T'} (u : T' ⟶ T) {y} (hy : y ∈ H T) : u ≫ y ∈ H T' :=
    (Category.assoc ..).trans ((u ≫= hy).trans (Category.assoc ..).symm)
  have hV (V) : a V / c ∈ H _ := by
    obtain ⟨v, hv⟩ := exists_valueHom J hF V
    have : HasValue J V (α / mapPoint J (IsScalarTower.toAlgHom K k F) c) (a V / c) := by
      rw [hv, map_div, (hv _ _).1 (hJ.value V), (hv _ _).1 (hasValue_const J hF V c)]
    exact (this.comp f).unique hF (h ▸ this.comp g)
  have hk (y : Point J k) : y ∈ H _ := by
    obtain ⟨D, hD, rfl⟩ := hJ.jacobi y
    have hc : ∏ V ∈ D.support, c ^ D V = 1 :=
      (map_prod (zpowersHom _ c) (fun V => .ofAdd (D V)) _).symm.trans
        ((congrArg (c ^ ·) hD).trans (zpow_zero c))
    have := (H _).prod_mem (t := D.support) fun V _ => zpow_mem (hV V) (D V)
    simpa only [div_zpow, Finset.prod_div_distrib, hc, div_one, Finsupp.prod] using this
  have hα : α ∈ H _ :=
    div_mul_cancel α (mapPoint J (IsScalarTower.toAlgHom K k F) c) ▸ (H _).mul_mem h (hH _ (hk c))
  have hR (R : Type) [Field R] [Algebra K R] (y : Point J R) : y ≫ f = y ≫ g := by
    let i : k →ₐ[K] AlgebraicClosure R := IsAlgClosed.lift
    let := i.toAlgebra
    have := IsScalarTower.of_algHom i
    apply Hom.mapPoint_injective A (IsScalarTower.toAlgHom K R (AlgebraicClosure R))
    rw [← mapPoint_comp, ← mapPoint_comp]
    refine (Subgroup.closure_le (H _)).2 ?_ ((hJ.generates (AlgebraicClosure R)).ge trivial)
    rintro _ (⟨y, rfl⟩ | ⟨e, rfl⟩)
    exacts [hH _ (hk y), hH _ hα]
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.X.hom
  refine Over.OverMorphism.ext (ext_of_fromSpecResidueField_eq _ _ A.X.hom _ dense_univ
    (fun z _ => ?_) ((Over.w f).trans (Over.w g).symm))
  obtain ⟨i, hi⟩ := Spec.map_surjective (J.X.left.fromSpecResidueField z ≫ J.X.hom)
  let : Algebra K (J.X.left.residueField z) := i.hom.toAlgebra
  exact congrArg (·.left) (hR (J.X.left.residueField z) (Over.homMk _ hi.symm))

theorem exists_isAlbanese [CharZero K] (jacobian : JacobianExists) (rigid : Rigidity)
    (curves : CurvesOver K) [Algebra F₀ F] [IsScalarTower K F₀ F] [Algebra.IsPushout K k F₀ F]
    (C : SmoothCurve K) (hC : IsProper C.X.hom) (x : specAlong (algebraMap K F₀) ⟶ C.X)
    (hp : IsPreimmersion x.left) (hd : IsDominant x.left) (hF₀ : Fn K F₀) (hF : Fn k F) (V : Pl K F₀)
    (hV : ∀ z ∈ V.1, ∃ c : K, V.1.valuation (z - algebraMap K F₀ c) < 1) :
    ∃ (J : AbelianVariety K) (j : C.X ⟶ J.X) (a : Pl k F → Point J k), IsAlbanese J (difference j) ∧
      IsJacobian J ((specHom (IsScalarTower.toAlgHom K F₀ F) ≫ x) ≫ j) a := by
  obtain ⟨J, α, a, hJ, hα⟩ := jacobian K k F₀ F hF₀ ⟨V, hV⟩
  obtain ⟨j, rfl⟩ := (bijective_comp curves C x hp hd J).2 α
  obtain ⟨x₀⟩ := nonempty_rationalPoint hC x V hV
  have := geometricallyIntegral C
  refine ⟨J, j, a, ⟨by rw [lift_difference, div_self'], fun A φ hφ => ?_⟩, by rwa [Category.assoc]⟩
  obtain ⟨β, rfl⟩ := rigid K C.X A φ x₀ hφ
  obtain ⟨f, c, hf, hβ⟩ := hα A (x ≫ β)
  let u : 𝟙_ _ ⟶ specAlong (algebraMap K K) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Spec.map_id _))
  have hu : specHom (Algebra.ofId K F₀) = toUnit _ ≫ u :=
    Over.OverMorphism.ext (Category.comp_id _).symm
  have h : difference j ≫ f = difference β := by
    obtain rfl : β = (j ≫ f) * (toUnit _ ≫ u ≫ c) := (bijective_comp curves C x hp hd A).1 <| by
      simp only [hβ, MonObj.comp_mul, comp_toUnit_assoc, mapPoint, MonoidHom.mk'_apply, hu,
        Category.assoc]
    simp only [difference, GrpObj.div_comp, MonObj.comp_mul, comp_toUnit_assoc, Category.assoc,
      mul_div_mul_right_eq_div]
  refine ⟨f, ⟨hf, h⟩, fun g ⟨_, hg⟩ => hom_ext hF hJ (toUnit _ ≫ x₀ ≫ j) ?_⟩
  have := lift (specHom (IsScalarTower.toAlgHom K F₀ F) ≫ x)
    (specHom (IsScalarTower.toAlgHom K k F) ≫ toUnit _ ≫ x₀) ≫= hg.trans h.symm
  rwa [← Category.assoc _ _ g, ← Category.assoc _ _ f, lift_difference] at this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.WithPoint
