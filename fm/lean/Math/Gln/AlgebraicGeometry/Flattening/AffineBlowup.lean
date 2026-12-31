import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

namespace AffineBlowup₂

lemma dom {W P : Scheme.{u}} (γ : W ⟶ P) [QuasiCompact γ] :
    IsSchemeTheoreticallyDominant γ.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : P.affineOpens => ⟨γ.imageι ⁻¹ᵁ U.1, U.2.preimage γ.imageι⟩)
    (γ.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top P)) fun U => ?_⟩
  refine le_antisymm ((γ.toImage.ideal_ker_le _).trans ?_) bot_le
  exact ((RingHom.injective_iff_ker_eq_bot _).1 (γ.toImage_app_injective U)).le

lemma mem_range {B D : CommRingCat.{u}} {Q : Scheme.{u}} (δ : Spec B ⟶ Q) (π : Q ⟶ Spec D)
    (ψ : D ⟶ B) (h : δ ≫ π = Spec.map ψ) (d : D) :
    ψ d ∈ (δ.appTop ≫ (Scheme.ΓSpecIso B).hom).hom.range := by
  have e : ((Scheme.ΓSpecIso D).inv ≫ π.appTop) ≫ δ.appTop ≫ (Scheme.ΓSpecIso B).hom = ψ := by
    rw [Category.assoc, ← Category.assoc π.appTop, ← Scheme.Hom.comp_appTop, h,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact ⟨((Scheme.ΓSpecIso D).inv ≫ π.appTop) d, by rw [← e]; rfl⟩

lemma gens {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (h : φ.FiniteType) :
    ∃ (n : ℕ) (x : Fin n → B), ∀ T : Subring B, (∀ a, φ a ∈ T) → (∀ i, x i ∈ T) → ∀ b, b ∈ T := by
  let _ := φ.toAlgebra
  obtain ⟨n, F, hF⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).1 h
  refine ⟨n, fun i => F (MvPolynomial.X i), fun T h1 h2 b => ?_⟩
  obtain ⟨p, rfl⟩ := hF b
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.algHom_C]; exact h1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (h2 i)

lemma proper {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] [Algebra.FiniteType R A] (h : 𝒜 0 = 1) :
    ∃ τ : Proj 𝒜 ⟶ Spec (.of R), IsProper τ := by
  have : IsScalarTower R (𝒜 0) A :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := 𝒜 0) (A := A) fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) A := Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (by
      rintro ⟨p, hp⟩
      obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (h.le hp)
      exact ⟨y, rfl⟩)
  exact ⟨Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0))), inferInstance⟩

lemma away {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (f : A) (hf : f ∈ 𝒜 1) (θ : A →+* B)
    (h1 : θ f = 1) : ∃ ψ : HomogeneousLocalization.Away 𝒜 f →+* B, ∀ y ∈ 𝒜 1, ∃ d, ψ d = θ y := by
  have hu : IsUnit (θ f) := h1 ▸ isUnit_one
  refine ⟨(IsLocalization.Away.lift (S := Localization.Away f) f hu).comp (algebraMap _ _),
    fun y hy => ⟨HomogeneousLocalization.Away.mk 𝒜 hf 1 y (by simpa using hy), ?_⟩⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp [h1]

attribute [local instance] MvPolynomial.gradedAlgebra in
open MvPolynomial in
lemma proj (R : Type u) [CommRing R] (n : ℕ) : ∃ (T : Scheme.{u}) (τ : T ⟶ Spec (.of R))
    (D : CommRingCat.{u}) (a : Spec D ⟶ T), IsProper τ ∧ IsOpenImmersion a ∧
    ∀ (B : CommRingCat.{u}) (_ : R →+* B) (x : Fin n → B), ∃ ψ : D ⟶ B, ∀ i, ∃ d, ψ d = x i := by
  let 𝒜 := homogeneousSubmodule (Option (Fin n)) R
  have hX : ∀ o, (X o : MvPolynomial (Option (Fin n)) R) ∈ 𝒜 1 := fun o => isHomogeneous_X R o
  obtain ⟨τ, hτ⟩ := proper 𝒜 (by simp only [𝒜, homogeneousSubmodule_zero])
  refine ⟨Proj 𝒜, τ, .of (HomogeneousLocalization.Away 𝒜 (X none)),
    Proj.awayι 𝒜 (X none) (hX none) one_pos, hτ, inferInstance, fun B ρ x => ?_⟩
  obtain ⟨ψ, hψ⟩ := away 𝒜 (X none) (hX none)
    (eval₂Hom ρ (fun o : Option (Fin n) => o.elim 1 x)) (eval₂Hom_X' _ _ _)
  refine ⟨CommRingCat.ofHom ψ, fun i => ?_⟩
  obtain ⟨d, hd⟩ := hψ _ (hX (some i))
  exact ⟨d, hd.trans (eval₂Hom_X' _ _ _)⟩

end AffineBlowup₂

open AffineBlowup₂ in
theorem rowAff : RowAff.{u} := by
  intro S X _ _ f _ _ V W e
  obtain ⟨n, x, hx⟩ := gens _ (HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance V W e)
  obtain ⟨T, τ, D, a, _, _, H⟩ := proj (ULift.{u} ℤ) n
  obtain ⟨ψ, hψ⟩ := H Γ(X, W.1) ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) x
  have hZ : IsTerminal (Spec (.of (ULift.{u} ℤ))) := specULiftZIsTerminal
  let δ : Spec Γ(X, W.1) ⟶ pullback (hZ.from (Spec D)) (hZ.from (Spec Γ(S, V.1))) :=
    pullback.lift (Spec.map ψ) (Spec.map (f.appLE V.1 W.1 e)) (hZ.hom_ext _ _)
  have : IsClosedImmersion δ := IsClosedImmersion.of_surjective_of_isAffine δ (by
    have h1 : Function.Surjective (δ.appTop ≫ (Scheme.ΓSpecIso Γ(X, W.1)).hom).hom :=
      hx _ (mem_range δ _ _ (pullback.lift_snd _ _ _)) fun i => by
        obtain ⟨d, hd⟩ := hψ i
        rw [← hd]
        exact mem_range δ _ _ (pullback.lift_fst _ _ _) d
    exact (Function.Surjective.of_comp_iff'
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, W.1)).hom) _).1 h1)
  let m : pullback (hZ.from (Spec D)) (hZ.from (Spec Γ(S, V.1))) ⟶ pullback τ (hZ.from S) :=
    pullback.map _ _ _ _ a V.2.fromSpec (𝟙 _) (hZ.hom_ext _ _) (hZ.hom_ext _ _)
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have : IsOpenImmersion m := Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
  have : IsImmersion (δ ≫ m) := inferInstance
  have : IsIso W.2.isoSpec.hom := W.2.isoSpec.isIso_hom
  have hm : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ V.2.fromSpec := pullback.lift_snd _ _ _
  have hδ : δ ≫ pullback.snd _ _ = Spec.map (f.appLE V.1 W.1 e) := pullback.lift_snd _ _ _
  obtain ⟨γ, _, hγ⟩ : ∃ γ : W.1.toScheme ⟶ pullback τ (hZ.from S), IsImmersion γ ∧
      γ ≫ pullback.snd _ _ = W.1.ι ≫ f := by
    refine ⟨W.2.isoSpec.hom ≫ δ ≫ m, inferInstance, ?_⟩
    rw [Category.assoc, Category.assoc, hm, ← Category.assoc δ, hδ,
      IsAffineOpen.SpecMap_appLE_fromSpec f V.2 W.2 e, ← Category.assoc]
    exact congrArg (· ≫ f) (Iso.hom_inv_id_assoc _ _)
  have : IsAffine W.1.toScheme := W.2
  have : QuasiSeparatedSpace (pullback τ (hZ.from S) : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd τ (hZ.from S))
  have : QuasiCompact γ := inferInstance
  have := dom γ
  exact ⟨Cpt.mk γ.image γ.toImage (γ.imageι ≫ pullback.snd _ _)
    (by rw [← Category.assoc, Scheme.Hom.toImage_imageι, hγ])⟩

end FlatteningTheory
