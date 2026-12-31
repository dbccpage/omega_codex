import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.DirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SubalgebraStages
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.SubalgebraStagesLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphismEquality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Subalgebras.FinitelyGeneratedRestrictScalars
section
namespace FermatProofs.S_Algebra_exists_finitePresentation_tensorProduct_algEquiv_of_isDirectLimit

set_option autoImplicit false

open scoped TensorProduct

universe u v w w'

namespace AlgSpreadDirected

theorem range_mono {ι : Type u} [Preorder ι]
    {G : ι → Type v} [∀ i, CommRing (G i)] (f : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(f i j h)]
    {R : Type w} [CommRing R] [∀ i, Algebra (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    {i j : ι} (hij : i ≤ j) :
    Set.range (algebraMap (G i) R) ⊆ Set.range (algebraMap (G j) R) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f i j hij x, hR.compatibility i j hij x⟩

theorem exists_subset_range_of_finite {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {G : ι → Type v} [∀ i, CommRing (G i)] (f : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(f i j h)]
    {R : Type w} [CommRing R] [∀ i, Algebra (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    {s : Set R} (hs : s.Finite) :
    ∃ i : ι, s ⊆ Set.range (algebraMap (G i) R) := by
  classical

  let idx : R → ι := fun r => (hR.surj r).choose
  have hidx : ∀ r : R, r ∈ Set.range (algebraMap (G (idx r)) R) := fun r =>
    let ⟨x, hx⟩ := (hR.surj r).choose_spec
    ⟨x, hx⟩
  obtain ⟨M, hM⟩ := Finset.exists_le (hs.toFinset.image idx)
  refine ⟨M, fun r hr => ?_⟩
  have hle : idx r ≤ M := hM _ (Finset.mem_image_of_mem idx (hs.mem_toFinset.mpr hr))
  exact range_mono f hR hle (hidx r)

end AlgSpreadDirected

open AlgSpreadDirected in
theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (G : ι → Type v) [∀ i, CommRing (G i)] (f : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [∀ i, Algebra (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w') [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A] :
    ∃ (i : ι) (A₀ : Type v) (_ : CommRing A₀) (_ : Algebra (G i) A₀)
      (_ : Algebra.FinitePresentation (G i) A₀), Nonempty ((R ⊗[G i] A₀) ≃ₐ[R] A) := by
  classical

  let P := Algebra.Presentation.ofFinitePresentation R A

  obtain ⟨i, hi⟩ := exists_subset_range_of_finite f hR (s := P.coeffs) Algebra.Presentation.finite_coeffs

  letI : Algebra (G i) A := ((algebraMap R A).comp (algebraMap (G i) R)).toAlgebra
  haveI : IsScalarTower (G i) R A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : P.HasCoeffs (G i) := ⟨hi⟩
  exact ⟨i, P.ModelOfHasCoeffs (G i), inferInstance, inferInstance, inferInstance,
    ⟨P.tensorModelOfHasCoeffsEquiv (G i)⟩⟩
end S_Algebra_exists_finitePresentation_tensorProduct_algEquiv_of_isDirectLimit
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u v w w'

theorem Algebra.exists_finitePresentation_tensorProduct_algEquiv_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (G : ι → Type v) [∀ i, CommRing (G i)] (f : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [∀ i, Algebra (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w') [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A] :
    ∃ (i : ι) (A₀ : Type v) (_ : CommRing A₀) (_ : Algebra (G i) A₀)
      (_ : Algebra.FinitePresentation (G i) A₀), Nonempty ((R ⊗[G i] A₀) ≃ₐ[R] A) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_finitePresentation_tensorProduct_algEquiv_of_isDirectLimit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_isAffine_of_locallyOfFinitePresentation

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AffineNoetherianApproximation

variable {A₀ R A : Type u} [CommRing A₀] [CommRing R] [CommRing A] [Algebra A₀ R] [Algebra R A] [Algebra A₀ A]

abbrev Idx (s : Finset A) : Type u :=
  {S : Subalgebra A₀ A // S.FG ∧ (↑s : Set A) ⊆ S ∧ Set.range (algebraMap R A) ⊆ S}

theorem idx_directed (s : Finset A) (a b : Idx (A₀ := A₀) (R := R) s) : ∃ c : Idx (A₀ := A₀) (R := R) s, a ≤ c ∧ b ≤ c :=
  ⟨⟨a.1 ⊔ b.1, a.2.1.sup b.2.1, a.2.2.1.trans (SetLike.coe_subset_coe.mpr le_sup_left),
    a.2.2.2.trans (SetLike.coe_subset_coe.mpr le_sup_left)⟩, (le_sup_left : a.1 ≤ a.1 ⊔ b.1),
    (le_sup_right : b.1 ≤ a.1 ⊔ b.1)⟩

scoped instance (s : Finset A) : IsDirected (Idx (A₀ := A₀) (R := R) s) (· ≤ ·) := ⟨idx_directed s⟩

scoped instance (s : Finset A) : IsDirectedOrder (Idx (A₀ := A₀) (R := R) s) := ⟨idx_directed s⟩

def stageMap (s : Finset A) (i j : Idx (A₀ := A₀) (R := R) s) (h : i ≤ j) : ↥i.1 →+* ↥j.1 :=
  (Subalgebra.inclusion h).toRingHom

scoped instance directedSystem (s : Finset A) :
    DirectedSystem (fun i : Idx (A₀ := A₀) (R := R) s => ↥i.1) (fun i j h => ⇑(stageMap s i j h)) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

theorem isDirectLimit (s : Finset A) [Nonempty (Idx (A₀ := A₀) (R := R) s)] :
    IsDirectLimit (fun (i j : Idx (A₀ := A₀) (R := R) s) h => ⇑(stageMap s i j h)) (fun i => ⇑(algebraMap (↥i.1) A)) := by
  classical
  refine ⟨fun a => ?_, fun i j mi mj h => ?_, fun _ _ _ _ => rfl⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Idx (A₀ := A₀) (R := R) s))
    have hfg : (Algebra.adjoin A₀ ({a} : Set A)).FG := by simpa using Subalgebra.fg_adjoin_finset (R := A₀) {a}
    refine ⟨⟨i.1 ⊔ Algebra.adjoin A₀ {a}, i.2.1.sup hfg, i.2.2.1.trans (SetLike.coe_subset_coe.mpr le_sup_left),
      i.2.2.2.trans (SetLike.coe_subset_coe.mpr le_sup_left)⟩, ⟨a, ?_⟩, rfl⟩
    exact (le_sup_right : Algebra.adjoin A₀ {a} ≤ i.1 ⊔ Algebra.adjoin A₀ {a}) (Algebra.self_mem_adjoin_singleton A₀ a)
  · obtain ⟨k, hik, hjk⟩ := idx_directed s i j
    exact ⟨k, hik, hjk, Subtype.ext h⟩

end AffineNoetherianApproximation
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_isAffine_of_locallyOfFinitePresentation.AffineNoetherianApproximation"

open AffineNoetherianApproximation in
theorem m1_main
    {A₀ R A : Type u} [CommRing A₀] [CommRing R] [CommRing A] [Algebra A₀ R] [Algebra R A] [Algebra A₀ A]
    [IsScalarTower A₀ R A] [Algebra.FiniteType A₀ R]
    {X : Scheme.{u}} [IsAffine X] (g : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFinitePresentation g]
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsAffine X₀ ∧ LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  classical

  obtain ⟨genR, hgenR⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A₀ R).FG)
  let t₀ : Finset A := s ∪ genR.image (algebraMap R A)
  have hrange : Set.range (algebraMap R A) ⊆ Algebra.adjoin A₀ (↑t₀ : Set A) := by
    rintro _ ⟨r, rfl⟩
    have hr : r ∈ Algebra.adjoin A₀ (↑genR : Set R) := by rw [hgenR]; trivial
    have : (algebraMap R A) r = (IsScalarTower.toAlgHom A₀ R A) r := rfl
    rw [this]
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin A₀ (↑genR : Set R) ≤
      (Algebra.adjoin A₀ (↑t₀ : Set A)).comap (IsScalarTower.toAlgHom A₀ R A)) hr
    intro x hx
    show (IsScalarTower.toAlgHom A₀ R A) x ∈ Algebra.adjoin A₀ (↑t₀ : Set A)
    apply Algebra.subset_adjoin
    apply Finset.mem_coe.mpr
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ hx
  haveI : Nonempty (Idx (A₀ := A₀) (R := R) s) :=
    ⟨⟨Algebra.adjoin A₀ (↑t₀ : Set A), Subalgebra.fg_adjoin_finset t₀,
      fun x hx => Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ hx)), hrange⟩⟩

  let B : Type u := Γ(X, ⊤)
  let φ : A →+* B := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  have hφ : RingHom.FinitePresentation φ := by
    have h1 : RingHom.FinitePresentation g.appTop.hom :=
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp inferInstance
    exact RingHom.finitePresentation_respectsIso.2 g.appTop.hom
      (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv h1
  letI algB : Algebra A B := φ.toAlgebra
  haveI : Algebra.FinitePresentation A B := hφ
  have hg : g = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) := by
    have h1 := Scheme.isoSpec_hom_naturality g
    rw [Scheme.isoSpec_Spec_hom] at h1
    have h2 : Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv = 𝟙 _ := by
      rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    calc g = g ≫ (Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv) := by
          rw [h2, Category.comp_id]
      _ = (X.isoSpec.hom ≫ Spec.map g.appTop) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
          rw [← Category.assoc, ← h1]
      _ = X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop) := by
          rw [Category.assoc, ← Spec.map_comp]
      _ = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) := by
          rw [show CommRingCat.ofHom φ = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop from by
            rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom]]

  obtain ⟨i, A', instCommRing₂, instAlg, instFP, ⟨e⟩⟩ :=
    Algebra.exists_finitePresentation_tensorProduct_algEquiv_of_isDirectLimit
      (fun i : Idx (A₀ := A₀) (R := R) s => ↥i.1) (fun i j h => stageMap s i j h) A (isDirectLimit s) B

  let T : Subalgebra A₀ A := i.1
  let e' : CommRingCat.of (A ⊗[↥T] A') ≅ CommRingCat.of B := e.toRingEquiv.toCommRingCatIso
  let eS : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of (A ⊗[↥T] A')) := Scheme.Spec.mapIso e'.op
  have heS : eS.hom = Spec.map e'.hom := rfl
  let e₁ : Spec (CommRingCat.of (A ⊗[↥T] A')) ≅ X := (X.isoSpec ≪≫ eS).symm
  let inR := CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ↥T) (A := A) (B := A')).toRingHom
  let inL := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := ↥T) (A := A) (B := A'))
  refine ⟨T, i.2.1, i.2.2.1, i.2.2.2, Spec (CommRingCat.of A'), Spec.map (CommRingCat.ofHom (algebraMap (↥T) A')),
    e₁.inv ≫ Spec.map inR, inferInstance, ?_, inferInstance, inferInstance, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr instFP)
  · have hP := (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct (↥T) A A')).flip
    refine hP.of_iso e₁ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    ·
      rw [Iso.refl_hom, Category.comp_id, hg]
      show Spec.map inL = (eS.inv ≫ X.isoSpec.inv) ≫ X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ)
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      have : eS.inv = Spec.map e'.inv := rfl
      rw [this, ← Spec.map_comp]
      congr 1
      ext x
      show (Algebra.TensorProduct.includeLeftRingHom (R := ↥T) (A := A) (B := A')) x = e.toRingEquiv.symm (φ x)
      rw [RingEquiv.eq_symm_apply]
      show e (algebraMap A (A ⊗[↥T] A') x) = φ x
      rw [AlgEquiv.commutes]
      rfl

theorem solution
    {A₀ R A : Type u} [CommRing A₀] [CommRing R] [CommRing A] [Algebra A₀ R] [Algebra R A] [Algebra A₀ A]
    [IsScalarTower A₀ R A] [Algebra.FiniteType A₀ R]
    {X : Scheme.{u}} [IsAffine X] (g : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFinitePresentation g]
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsAffine X₀ ∧ LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) :=
  m1_main g s
end S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_isAffine_of_locallyOfFinitePresentation
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_fg_subalgebra_isPullback_of_isAffine_of_locallyOfFinitePresentation
    {A₀ R A : Type u} [CommRing A₀] [CommRing R] [CommRing A] [Algebra A₀ R] [Algebra R A] [Algebra A₀ A]
    [IsScalarTower A₀ R A] [Algebra.FiniteType A₀ R]
    {X : Scheme.{u}} [IsAffine X] (g : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFinitePresentation g]
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsAffine X₀ ∧ LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_isAffine_of_locallyOfFinitePresentation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_opens_preimage_eq_of_isCompact

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [QuasiSeparated f]
    (W : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A)))).Opens)
    (hW : IsCompact (W : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A)))))) (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ W₀ : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))).Opens,
        IsCompact (W₀ : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))) ∧
        ∀ q : pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
            pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
          q ≫ pullback.fst f _ = pullback.fst f _ →
          q ≫ pullback.snd f _ = pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
          q ⁻¹ᵁ W₀ = W := by
  classical
  let ι : Type u := {T : Subalgebra A₀ A // T.FG ∧ (↑s : Set A) ⊆ T}
  haveI : Nonempty ι := ⟨⟨Algebra.adjoin A₀ ↑s, Subalgebra.fg_adjoin_finset s, Algebra.subset_adjoin⟩⟩
  haveI : IsDirected ι (· ≤ ·) := ⟨fun T₁ T₂ =>
    ⟨⟨T₁.1 ⊔ T₂.1, T₁.2.1.sup T₂.2.1, T₁.2.2.trans (SetLike.coe_subset_coe.mpr le_sup_left)⟩,
      (le_sup_left : T₁.1 ≤ T₁.1 ⊔ T₂.1), (le_sup_right : T₂.1 ≤ T₁.1 ⊔ T₂.1)⟩⟩
  let S : ι →o Subalgebra A₀ A := ⟨fun T => T.1, fun _ _ h => h⟩
  have hS : ∀ a : A, ∃ i, a ∈ S i := fun a =>
    ⟨⟨Algebra.adjoin A₀ ↑(insert a s), Subalgebra.fg_adjoin_finset _,
        fun x hx => Algebra.subset_adjoin (by simp [hx])⟩,
      Algebra.subset_adjoin (by simp)⟩
  obtain ⟨hc⟩ := SubalgebraStages.nonempty_isLimit_cone S hS f
  obtain ⟨i, W₀, hW₀c, hW₀⟩ :=
    exists_preimage_eq (SubalgebraStages.diagram S f) (SubalgebraStages.cone S f) hc W hW
  refine ⟨(Opposite.unop i).1, (Opposite.unop i).2.1, (Opposite.unop i).2.2, W₀, hW₀c, fun q hq₁ hq₂ => ?_⟩

  have hq : q = SubalgebraStages.leg S f (Opposite.unop i) := by
    apply pullback.hom_ext
    · rw [hq₁, SubalgebraStages.leg_fst]
    · rw [hq₂, SubalgebraStages.leg_snd]
  rw [hq]
  exact hW₀
end S_AlgebraicGeometry_exists_fg_subalgebra_opens_preimage_eq_of_isCompact
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_fg_subalgebra_opens_preimage_eq_of_isCompact
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [QuasiSeparated f]
    (W : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A)))).Opens)
    (hW : IsCompact (W : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A)))))) (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ W₀ : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))).Opens,
        IsCompact (W₀ : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))) ∧
        ∀ q : pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
            pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
          q ≫ pullback.fst f _ = pullback.fst f _ →
          q ≫ pullback.snd f _ = pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
          q ⁻¹ᵁ W₀ = W := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_opens_preimage_eq_of_isCompact.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace IsoDesc

variable {A₀ : Type u} [CommRing A₀]

noncomputable abbrev XR {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) (R : Type u) [CommRing R] [Algebra A₀ R] : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))

section Stage

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀))
  {R R' : Type u} [CommRing R] [Algebra A₀ R] [CommRing R'] [Algebra A₀ R']
  (φ : R →+* R') (hφ : φ.comp (algebraMap A₀ R) = algebraMap A₀ R')

include hφ in
theorem spec_comp : Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap A₀ R)) =
    Spec.map (CommRingCat.ofHom (algebraMap A₀ R')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]

noncomputable def stMap : XR f R' ⟶ XR f R :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ))
    (by rw [pullback.condition, Category.assoc, spec_comp φ hφ])

@[scoped simp, reassoc] theorem stMap_fst : stMap f φ hφ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
@[scoped simp, reassoc] theorem stMap_snd : stMap f φ hφ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ) :=
  pullback.lift_snd _ _ _

theorem eq_stMap (q : XR f R' ⟶ XR f R) (h1 : q ≫ pullback.fst _ _ = pullback.fst _ _)
    (h2 : q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ)) : q = stMap f φ hφ := by
  apply pullback.hom_ext
  · rw [h1, stMap_fst]
  · rw [h2, stMap_snd]

end Stage

section Comp

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀))
  {R R' R'' : Type u} [CommRing R] [Algebra A₀ R] [CommRing R'] [Algebra A₀ R'] [CommRing R''] [Algebra A₀ R'']
  (φ : R →+* R') (hφ : φ.comp (algebraMap A₀ R) = algebraMap A₀ R')
  (ψ : R' →+* R'') (hψ : ψ.comp (algebraMap A₀ R') = algebraMap A₀ R'')
  (χ : R →+* R'') (hχ : χ.comp (algebraMap A₀ R) = algebraMap A₀ R'') (h : ψ.comp φ = χ)

include h in
theorem stMap_stMap : stMap f ψ hψ ≫ stMap f φ hφ = stMap f χ hχ := by
  apply pullback.hom_ext
  · rw [Category.assoc, stMap_fst, stMap_fst, stMap_fst]
  · rw [Category.assoc, stMap_snd, stMap_snd_assoc, stMap_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

end Comp

section BC

variable {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (CommRingCat.of A₀)) (f₂ : X₂ ⟶ Spec (CommRingCat.of A₀))
  {R R' : Type u} [CommRing R] [Algebra A₀ R] [CommRing R'] [Algebra A₀ R']
  (φ : R →+* R') (hφ : φ.comp (algebraMap A₀ R) = algebraMap A₀ R')
  (g₀ : XR f₁ R ⟶ XR f₂ R) (hg₀ : g₀ ≫ pullback.snd _ _ = pullback.snd _ _)

noncomputable def bc : XR f₁ R' ⟶ XR f₂ R' :=
  pullback.lift (stMap f₁ φ hφ ≫ g₀ ≫ pullback.fst _ _) (pullback.snd _ _)
    (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc g₀, hg₀, stMap_snd_assoc, spec_comp φ hφ])

@[scoped simp, reassoc] theorem bc_fst : bc f₁ f₂ φ hφ g₀ hg₀ ≫ pullback.fst _ _ = stMap f₁ φ hφ ≫ g₀ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _
@[scoped simp, reassoc] theorem bc_snd : bc f₁ f₂ φ hφ g₀ hg₀ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

theorem baseChangeHom_comp_stMap : bc f₁ f₂ φ hφ g₀ hg₀ ≫ stMap f₂ φ hφ = stMap f₁ φ hφ ≫ g₀ := by
  apply pullback.hom_ext
  · rw [Category.assoc, stMap_fst, bc_fst, Category.assoc]
  · rw [Category.assoc, stMap_snd, bc_snd_assoc, Category.assoc, hg₀, stMap_snd]

theorem stMap_comp_baseChangeHom_of_comm {A : Type u} [CommRing A] [Algebra A₀ A]
    (ψ : R →+* A) (hψ : ψ.comp (algebraMap A₀ R) = algebraMap A₀ A)
    (ψ' : R' →+* A) (hψ' : ψ'.comp (algebraMap A₀ R') = algebraMap A₀ A) (hcomp : ψ'.comp φ = ψ)
    (e : XR f₁ A ⟶ XR f₂ A) (he : e ≫ pullback.snd _ _ = pullback.snd _ _)
    (h : stMap f₁ ψ hψ ≫ g₀ = e ≫ stMap f₂ ψ hψ) :
    stMap f₁ ψ' hψ' ≫ bc f₁ f₂ φ hφ g₀ hg₀ = e ≫ stMap f₂ ψ' hψ' := by
  apply pullback.hom_ext
  · rw [Category.assoc, bc_fst, ← Category.assoc, stMap_stMap f₁ φ hφ ψ' hψ' ψ hψ hcomp, ← Category.assoc, h,
      Category.assoc, Category.assoc, stMap_fst, stMap_fst]
  · rw [Category.assoc, bc_snd, stMap_snd, Category.assoc, stMap_snd, ← Category.assoc, he]

end BC

end IsoDesc
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation.IsoDesc"

namespace IsoDesc

section Main

variable {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]

theorem inclusion_comp_algebraMap {T T' : Subalgebra A₀ A} (h : T ≤ T') :
    (Subalgebra.inclusion h).toRingHom.comp (algebraMap A₀ ↥T) = algebraMap A₀ ↥T' :=
  RingHom.ext fun _ => rfl

theorem val_comp_algebraMap (T : Subalgebra A₀ A) : T.val.toRingHom.comp (algebraMap A₀ ↥T) = algebraMap A₀ A :=
  RingHom.ext fun _ => rfl

theorem val_comp_inclusion {T T' : Subalgebra A₀ A} (h : T ≤ T') :
    T'.val.toRingHom.comp (Subalgebra.inclusion h).toRingHom = T.val.toRingHom :=
  RingHom.ext fun _ => rfl

theorem exists_fg_stMap_comp_eq {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [LocallyOfFinitePresentation f]
    (B : Subalgebra A₀ A) (a : XR f ↥B ⟶ XR f ↥B) (ha : a ≫ pullback.snd _ _ = pullback.snd _ _)
    (hlim : stMap f B.val.toRingHom (val_comp_algebraMap B) ≫ a = stMap f B.val.toRingHom (val_comp_algebraMap B)) :
    ∃ T' : Subalgebra ↥B A, T'.FG ∧
      pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥B))))
          (Spec.map (CommRingCat.ofHom (algebraMap ↥B ↥T'))) ≫ a =
        pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥B))))
          (Spec.map (CommRingCat.ofHom (algebraMap ↥B ↥T'))) := by

  let sndB := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥B)))
  let gA := Spec.map (CommRingCat.ofHom (algebraMap ↥B A))
  have hvB : (algebraMap ↥B A : ↥B →+* A) = B.val.toRingHom := rfl
  have hvB' : (algebraMap ↥B A).comp (algebraMap A₀ ↥B) = algebraMap A₀ A := val_comp_algebraMap B
  let r : pullback sndB gA ⟶ XR f A :=
    pullback.lift (pullback.fst sndB gA ≫ pullback.fst f _) (pullback.snd sndB gA) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
      show _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥B A)) ≫ _ = _
      rw [spec_comp (algebraMap ↥B A) hvB'])
  have hr : r ≫ stMap f B.val.toRingHom (val_comp_algebraMap B) = pullback.fst sndB gA := by
    apply pullback.hom_ext
    · rw [Category.assoc, stMap_fst, pullback.lift_fst]
    · rw [Category.assoc, stMap_snd, pullback.lift_snd_assoc, ← hvB]
      exact (pullback.condition (f := sndB) (g := gA)).symm
  have hab : pullback.fst sndB gA ≫ a = pullback.fst sndB gA ≫ 𝟙 _ := by
    rw [Category.comp_id, ← hr, Category.assoc, hlim]
  obtain ⟨T', hT'fg, -, hEq⟩ := AlgebraicGeometry.exists_fg_subalgebra_pullback_fst_comp_eq_of_locallyOfFiniteType (A₀ := ↥B) (A := A) sndB sndB a (𝟙 _)
    (by rw [ha]) (Category.id_comp _) hab ∅
  exact ⟨T', hT'fg, by rw [hEq, Category.comp_id]⟩

end Main
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation.IsoDesc"

end IsoDesc
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation.IsoDesc"

open IsoDesc in
theorem solution
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (CommRingCat.of A₀)) (f₂ : X₂ ⟶ Spec (CommRingCat.of A₀))
    [QuasiCompact f₁] [QuasiSeparated f₁] [LocallyOfFinitePresentation f₁]
    [QuasiCompact f₂] [QuasiSeparated f₂] [LocallyOfFinitePresentation f₂]
    (e : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ≅
      pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))
    (he : e.hom ≫ pullback.snd f₂ _ = pullback.snd f₁ _) (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ e₀ : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ≅
          pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
        e₀.hom ≫ pullback.snd f₂ _ = pullback.snd f₁ _ ∧
        ∀ (q₁ : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
              pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
          (q₂ : pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
              pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))),
          q₁ ≫ pullback.fst f₁ _ = pullback.fst f₁ _ →
          q₁ ≫ pullback.snd f₁ _ = pullback.snd f₁ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
          q₂ ≫ pullback.fst f₂ _ = pullback.fst f₂ _ →
          q₂ ≫ pullback.snd f₂ _ = pullback.snd f₂ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
          q₁ ≫ e₀.hom = e.hom ≫ q₂ := by
  classical

  obtain ⟨T₁, hT₁fg, hsT₁, g₀, hg₀snd, hg₀q⟩ := AlgebraicGeometry.exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation f₁ f₂ e.hom he s
  have he' : e.inv ≫ pullback.snd f₁ _ = pullback.snd f₂ _ := by rw [← he, e.inv_hom_id_assoc]
  obtain ⟨T₂, hT₂fg, hsT₂, h₀, hh₀snd, hh₀q⟩ := AlgebraicGeometry.exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation f₂ f₁ e.inv he' s

  have cg₀ : stMap f₁ T₁.val.toRingHom (val_comp_algebraMap T₁) ≫ g₀ = e.hom ≫ stMap f₂ T₁.val.toRingHom (val_comp_algebraMap T₁) :=
    hg₀q _ _ (stMap_fst _ _ _) (stMap_snd _ _ _) (stMap_fst _ _ _) (stMap_snd _ _ _)
  have ch₀ : stMap f₂ T₂.val.toRingHom (val_comp_algebraMap T₂) ≫ h₀ = e.inv ≫ stMap f₁ T₂.val.toRingHom (val_comp_algebraMap T₂) :=
    hh₀q _ _ (stMap_fst _ _ _) (stMap_snd _ _ _) (stMap_fst _ _ _) (stMap_snd _ _ _)

  let B : Subalgebra A₀ A := T₁ ⊔ T₂
  have hBfg : B.FG := hT₁fg.sup hT₂fg
  let ι₁ : ↥T₁ →+* ↥B := (Subalgebra.inclusion (le_sup_left : T₁ ≤ B)).toRingHom
  let ι₂ : ↥T₂ →+* ↥B := (Subalgebra.inclusion (le_sup_right : T₂ ≤ B)).toRingHom
  have hι₁ := inclusion_comp_algebraMap (le_sup_left : T₁ ≤ B)
  have hι₂ := inclusion_comp_algebraMap (le_sup_right : T₂ ≤ B)
  let gB := bc f₁ f₂ ι₁ hι₁ g₀ hg₀snd
  let hB := bc f₂ f₁ ι₂ hι₂ h₀ hh₀snd
  have hgBsnd : gB ≫ pullback.snd _ _ = pullback.snd _ _ := bc_snd _ _ _ _ _ _
  have hhBsnd : hB ≫ pullback.snd _ _ = pullback.snd _ _ := bc_snd _ _ _ _ _ _
  have cgB : stMap f₁ B.val.toRingHom (val_comp_algebraMap B) ≫ gB = e.hom ≫ stMap f₂ B.val.toRingHom (val_comp_algebraMap B) :=
    stMap_comp_baseChangeHom_of_comm f₁ f₂ ι₁ hι₁ g₀ hg₀snd _ _ _ _ (val_comp_inclusion le_sup_left) e.hom he cg₀
  have chB : stMap f₂ B.val.toRingHom (val_comp_algebraMap B) ≫ hB = e.inv ≫ stMap f₁ B.val.toRingHom (val_comp_algebraMap B) :=
    stMap_comp_baseChangeHom_of_comm f₂ f₁ ι₂ hι₂ h₀ hh₀snd _ _ _ _ (val_comp_inclusion le_sup_right) e.inv he' ch₀

  obtain ⟨T', hT'fg, hEq1⟩ := exists_fg_stMap_comp_eq f₁ B (gB ≫ hB) (by rw [Category.assoc, hhBsnd, hgBsnd])
    (by rw [← Category.assoc, cgB, Category.assoc, chB, e.hom_inv_id_assoc])
  obtain ⟨T'', hT''fg, hEq2⟩ := exists_fg_stMap_comp_eq f₂ B (hB ≫ gB) (by rw [Category.assoc, hgBsnd, hhBsnd])
    (by rw [← Category.assoc, chB, Category.assoc, cgB, e.inv_hom_id_assoc])
  let Ts : Subalgebra ↥B A := T' ⊔ T''
  obtain ⟨hTfg, hBT⟩ := Subalgebra.fg_restrictScalars_and_le_of_fg B hBfg Ts (hT'fg.sup hT''fg)
  let T : Subalgebra A₀ A := Ts.restrictScalars A₀
  have hBT' : B ≤ T := hBT
  let κ : ↥B →+* ↥T := (Subalgebra.inclusion hBT').toRingHom
  have hκ := inclusion_comp_algebraMap hBT'

  have hκ' : ∀ (T₀ : Subalgebra ↥B A) (hT₀ : T₀ ≤ Ts),
      (Subalgebra.inclusion hT₀).toRingHom.comp (algebraMap ↥B ↥T₀) = κ := fun T₀ hT₀ => RingHom.ext fun _ => rfl

  have key : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) (T₀ : Subalgebra ↥B A) (hT₀ : T₀ ≤ Ts)
      (a : XR f ↥B ⟶ XR f ↥B),
      pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥B))))
          (Spec.map (CommRingCat.ofHom (algebraMap ↥B ↥T₀))) ≫ a =
        pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥B))))
          (Spec.map (CommRingCat.ofHom (algebraMap ↥B ↥T₀))) →
      stMap f κ hκ ≫ a = stMap f κ hκ := by
    intro X f T₀ hT₀ a hEq
    let ρ : XR f ↥T ⟶ pullback (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥B))))
        (Spec.map (CommRingCat.ofHom (algebraMap ↥B ↥T₀))) :=
      pullback.lift (stMap f κ hκ) (pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hT₀).toRingHom)) (by
        rw [stMap_snd, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun φ : ↥B →+* ↥T => pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ≫
          Spec.map (CommRingCat.ofHom φ)) (hκ' T₀ hT₀).symm)
    have hρ : ρ ≫ pullback.fst _ _ = stMap f κ hκ := pullback.lift_fst _ _ _
    rw [← hρ, Category.assoc, hEq]

  let e₀ := bc f₁ f₂ κ hκ gB hgBsnd
  let e₀' := bc f₂ f₁ κ hκ hB hhBsnd
  have h1 : e₀ ≫ e₀' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, bc_fst, ← Category.assoc e₀, baseChangeHom_comp_stMap, Category.id_comp, Category.assoc, ← Category.assoc gB,
        ← Category.assoc (stMap f₁ κ hκ), key f₁ T' le_sup_left (gB ≫ hB) hEq1, stMap_fst]
    · rw [Category.assoc, bc_snd, bc_snd, Category.id_comp]
  have h2 : e₀' ≫ e₀ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, bc_fst, ← Category.assoc e₀', baseChangeHom_comp_stMap, Category.id_comp, Category.assoc, ← Category.assoc hB,
        ← Category.assoc (stMap f₂ κ hκ), key f₂ T'' le_sup_right (hB ≫ gB) hEq2, stMap_fst]
    · rw [Category.assoc, bc_snd, bc_snd, Category.id_comp]
  refine ⟨T, hTfg, fun x hx => hBT (le_sup_left (α := Subalgebra A₀ A) (a := T₁) (b := T₂) (hsT₁ hx)), ⟨e₀, e₀', h1, h2⟩,
    bc_snd f₁ f₂ κ hκ gB hgBsnd, ?_⟩
  intro q₁ q₂ hq₁ hq₁' hq₂ hq₂'
  rw [eq_stMap f₁ T.val.toRingHom (val_comp_algebraMap T) q₁ hq₁ hq₁', eq_stMap f₂ T.val.toRingHom (val_comp_algebraMap T) q₂ hq₂ hq₂']
  exact stMap_comp_baseChangeHom_of_comm f₁ f₂ κ hκ gB hgBsnd _ _ _ _ (val_comp_inclusion hBT') e.hom he cgB
end S_AlgebraicGeometry_exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (CommRingCat.of A₀)) (f₂ : X₂ ⟶ Spec (CommRingCat.of A₀))
    [QuasiCompact f₁] [QuasiSeparated f₁] [LocallyOfFinitePresentation f₁]
    [QuasiCompact f₂] [QuasiSeparated f₂] [LocallyOfFinitePresentation f₂]
    (e : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ≅
      pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))
    (he : e.hom ≫ pullback.snd f₂ _ = pullback.snd f₁ _) (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ e₀ : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ≅
          pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
        e₀.hom ≫ pullback.snd f₂ _ = pullback.snd f₁ _ ∧
        ∀ (q₁ : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
              pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
          (q₂ : pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
              pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))),
          q₁ ≫ pullback.fst f₁ _ = pullback.fst f₁ _ →
          q₁ ≫ pullback.snd f₁ _ = pullback.snd f₁ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
          q₂ ≫ pullback.fst f₂ _ = pullback.fst f₂ _ →
          q₂ ≫ pullback.snd f₂ _ = pullback.snd f₂ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom) →
          q₁ ≫ e₀.hom = e.hom ≫ q₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isPullback_glue_of_isPullback_of_isOpenImmersion

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace TwoOpenGlue

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {U₀ V₀ W₀ : Scheme.{u}} (u₀ : U₀ ⟶ Spec (CommRingCat.of R)) (v₀ : V₀ ⟶ Spec (CommRingCat.of R))
  (ia : W₀ ⟶ U₀) (ib : W₀ ⟶ V₀) [IsOpenImmersion ia] [IsOpenImmersion ib] (hab : ia ≫ u₀ = ib ≫ v₀)

noncomputable def F : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan W₀ (fun t : Bool => bif t then U₀ else V₀)
    (fun t => match t with
      | true => ia
      | false => ib)

scoped instance F_map_isOpenImmersion : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j),
    IsOpenImmersion ((F ia ib).map f) := by
  rintro i j ⟨⟩
  · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  · rename_i t
    cases t
    · exact inferInstanceAs (IsOpenImmersion ib)
    · exact inferInstanceAs (IsOpenImmersion ia)

noncomputable def X₀ : Scheme.{u} := colimit (F ia ib)

noncomputable def iU : U₀ ⟶ X₀ ia ib := colimit.ι (F ia ib) (some true)
noncomputable def iV : V₀ ⟶ X₀ ia ib := colimit.ι (F ia ib) (some false)
noncomputable def i0 : W₀ ⟶ X₀ ia ib := colimit.ι (F ia ib) none

scoped instance : IsOpenImmersion (iU ia ib) := inferInstanceAs (IsOpenImmersion (colimit.ι (F ia ib) (some true)))
scoped instance : IsOpenImmersion (iV ia ib) := inferInstanceAs (IsOpenImmersion (colimit.ι (F ia ib) (some false)))

theorem left_comp_gluingInclusion_eq : ia ≫ iU ia ib = i0 ia ib := colimit.w (F ia ib) (WidePushoutShape.Hom.init true)
theorem right_comp_gluingInclusion_eq : ib ≫ iV ia ib = i0 ia ib := colimit.w (F ia ib) (WidePushoutShape.Hom.init false)
theorem gluingInclusions_comm : ia ≫ iU ia ib = ib ≫ iV ia ib := by rw [left_comp_gluingInclusion_eq, right_comp_gluingInclusion_eq]

noncomputable def f₀ : X₀ ia ib ⟶ Spec (CommRingCat.of R) :=
  colimit.desc (F ia ib)
    (WidePushoutShape.mkCocone (ia ≫ u₀)
      (fun t => match t with
        | true => u₀
        | false => v₀)
      (by
        rintro ⟨⟩
        · show ib ≫ v₀ = ia ≫ u₀; rw [hab]
        · rfl))

theorem leftInclusion_comp_gluedStructureMap : iU ia ib ≫ f₀ u₀ v₀ ia ib hab = u₀ := colimit.ι_desc _ _
theorem rightInclusion_comp_gluedStructureMap : iV ia ib ≫ f₀ u₀ v₀ ia ib hab = v₀ := colimit.ι_desc _ _

theorem cover (x : ↥(X₀ ia ib)) :
    x ∈ Set.range (iU ia ib).base ∨ x ∈ Set.range (iV ia ib).base := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (F ia ib) x
  rcases i with _ | _ | _
  · left
    refine ⟨ia.base y, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    change (ia ≫ iU ia ib).base y = x
    rw [left_comp_gluingInclusion_eq]; exact hy
  · right; exact ⟨y, hy⟩
  · left; exact ⟨y, hy⟩

theorem range_union : Set.range (iU ia ib).base ∪ Set.range (iV ia ib).base = Set.univ :=
  Set.eq_univ_of_forall fun x => cover ia ib x

theorem preimage_inr_opensRange_inl : iV ia ib ⁻¹ᵁ (iU ia ib).opensRange = ib.opensRange := by
  ext y
  constructor
  · rintro ⟨x, hx⟩

    have := (Scheme.IsLocallyDirected.ι_eq_ι_iff (F ia ib) (i := some true) (j := some false)
      (xi := x) (xj := y)).mp hx
    obtain ⟨k, fi, fj, w, h1, h2⟩ := this
    revert fi fj w h1 h2
    rcases k with _ | _ | _ <;> intro fi fj w h1 h2
    ·
      have : fj = WidePushoutShape.Hom.init false := Subsingleton.elim _ _
      subst this
      exact ⟨w, h2⟩
    · exact nomatch fi
    · exact nomatch fj
  · rintro ⟨w, rfl⟩
    refine ⟨ia.base w, ?_⟩
    change (iU ia ib).base (ia.base w) = (iV ia ib).base (ib.base w)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, gluingInclusions_comm]

theorem isPullback_charts : IsPullback ia ib (iU ia ib) (iV ia ib) :=
  IsOpenImmersion.isPullback ia ib (iU ia ib) (iV ia ib) (gluingInclusions_comm ia ib).symm (preimage_inr_opensRange_inl ia ib)

section props
variable [QuasiCompact u₀] [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀]
  [QuasiCompact v₀] [QuasiSeparated v₀] [LocallyOfFinitePresentation v₀] [QuasiCompact (ia ≫ u₀)]

theorem lfp : LocallyOfFinitePresentation (f₀ u₀ v₀ ia ib hab) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
    (Scheme.IsLocallyDirected.openCover (F ia ib))).mpr
  rintro (_ | _ | _)
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change LocallyOfFinitePresentation (i0 ia ib ≫ f₀ u₀ v₀ ia ib hab)
    rw [← left_comp_gluingInclusion_eq, Category.assoc, leftInclusion_comp_gluedStructureMap]; infer_instance
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change LocallyOfFinitePresentation (iV ia ib ≫ f₀ u₀ v₀ ia ib hab)
    rw [rightInclusion_comp_gluedStructureMap]; infer_instance
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change LocallyOfFinitePresentation (iU ia ib ≫ f₀ u₀ v₀ ia ib hab)
    rw [leftInclusion_comp_gluedStructureMap]; infer_instance

theorem qc : QuasiCompact (f₀ u₀ v₀ ia ib hab) := by
  haveI : CompactSpace ↥U₀ := QuasiCompact.compactSpace_of_compactSpace u₀
  haveI : CompactSpace ↥V₀ := QuasiCompact.compactSpace_of_compactSpace v₀
  haveI : CompactSpace ↥(X₀ ia ib) := by
    constructor
    rw [← range_union ia ib]
    exact (isCompact_range (iU ia ib).base.hom.continuous).union
      (isCompact_range (iV ia ib).base.hom.continuous)
  exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr ‹_›

end props

namespace QuasiSeparatedGluing

variable {S Y' : Scheme.{u}} (f' : Y' ⟶ S)

noncomputable abbrev δ {P Q : Scheme.{u}} (jP : P ⟶ Y') (jQ : Q ⟶ Y') :
    pullback jP jQ ⟶ pullback (jP ≫ f') (jQ ≫ f') :=
  pullback.map jP jQ (jP ≫ f') (jQ ≫ f') (𝟙 P) (𝟙 Q) f' (Category.id_comp _).symm (Category.id_comp _).symm

theorem quasiCompact_δ_self {P : Scheme.{u}} (j : P ⟶ Y') [Mono j] [QuasiSeparated (j ≫ f')] :
    QuasiCompact (δ f' j j) := by
  haveI : IsIso (pullback.diagonal j) := inferInstance
  have h : δ f' j j = inv (pullback.diagonal j) ≫ pullback.diagonal (j ≫ f') := by
    rw [IsIso.eq_inv_comp]
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, pullback.diagonal_fst_assoc,
        Category.comp_id]
    · simp only [δ, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, pullback.diagonal_snd_assoc,
        Category.comp_id]
  rw [h]; infer_instance

theorem quasiCompact_δ_of_isPullback {P Q U : Scheme.{u}} (jA : P ⟶ Y') (jB : Q ⟶ Y')
    (uA : U ⟶ P) (uB : U ⟶ Q) (hsq : IsPullback uA uB jA jB)
    (hΓ : QuasiCompact (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    QuasiCompact (δ f' jA jB) := by
  have h1 : hsq.isoPullback.hom ≫ δ f' jA jB =
      pullback.lift uA uB (by rw [← Category.assoc, hsq.w, Category.assoc]) := by
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
    · simp only [δ, Category.assoc, pullback.lift_snd, Category.comp_id, IsPullback.isoPullback_hom_snd]
  have h2 : δ f' jA jB = hsq.isoPullback.inv ≫
      pullback.lift uA uB (by rw [← Category.assoc, hsq.w, Category.assoc]) := by
    rw [← h1, Iso.inv_hom_id_assoc]
  rw [h2]; infer_instance

theorem quasiCompact_δ_symm {P Q : Scheme.{u}} (jA : P ⟶ Y') (jB : Q ⟶ Y')
    [QuasiCompact (δ f' jA jB)] : QuasiCompact (δ f' jB jA) := by
  have h : δ f' jB jA = (pullbackSymmetry jB jA).hom ≫ δ f' jA jB ≫ (pullbackSymmetry (jA ≫ f') (jB ≫ f')).hom := by
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_snd_assoc]
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_fst_assoc]
  rw [h]; infer_instance

theorem quasiSeparated_glue {P Q U : Scheme.{u}}
    (jA : P ⟶ Y') (jB : Q ⟶ Y') [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : Set.range jA.base ∪ Set.range jB.base = Set.univ)
    [QuasiSeparated (jA ≫ f')] [QuasiSeparated (jB ≫ f')]
    (uA : U ⟶ P) (uB : U ⟶ Q) (hsq : IsPullback uA uB jA jB)
    (hΓ : QuasiCompact (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    QuasiSeparated f' := by
  classical
  let XU : Bool → Scheme.{u} := fun t => cond t P Q
  let fU : ∀ t : Bool, XU t ⟶ Y' := fun t => match t with
    | true => jA
    | false => jB
  have hfU : ∀ t : Bool, IsOpenImmersion (fU t) := by
    intro t; cases t
    · show IsOpenImmersion jB; infer_instance
    · show IsOpenImmersion jA; infer_instance
  let 𝒰 : Y'.OpenCover := ⟨⟨Bool, XU, fU⟩, ⟨by
      simpa using show ∀ y : Y', ∃ (t : Bool) (x : XU t), (fU t).base x = y from fun y => by
        have hy : y ∈ Set.range jA.base ∪ Set.range jB.base := by rw [hcov]; trivial
        rcases hy with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact ⟨true, x, hx⟩
        · exact ⟨false, x, hx⟩, by simpa using hfU⟩⟩
  have hδ : ∀ s t : Bool, QuasiCompact (δ f' (𝒰.f s) (𝒰.f t)) := by
    intro s t
    cases s <;> cases t
    · show QuasiCompact (δ f' jB jB); exact quasiCompact_δ_self f' jB
    · show QuasiCompact (δ f' jB jA)
      haveI := quasiCompact_δ_of_isPullback f' jA jB uA uB hsq hΓ
      exact quasiCompact_δ_symm f' jA jB
    · show QuasiCompact (δ f' jA jB); exact quasiCompact_δ_of_isPullback f' jA jB uA uB hsq hΓ
    · show QuasiCompact (δ f' jA jA); exact quasiCompact_δ_self f' jA
  constructor
  apply IsZariskiLocalAtTarget.of_openCover (P := @QuasiCompact) (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f' f')
  rintro ⟨s, t⟩
  have hP := pullback_map_diagonal_isPullback (𝒰.f s) (𝒰.f t) f'
  have e : hP.isoPullback.hom ≫ pullback.snd _ _ = δ f' (𝒰.f s) (𝒰.f t) := hP.isoPullback_hom_snd
  have h3 : QuasiCompact (hP.isoPullback.hom ≫ pullback.snd _ _) := by rw [e]; exact hδ s t
  exact (MorphismProperty.cancel_left_of_respectsIso @QuasiCompact hP.isoPullback.hom _).mp h3

end QuasiSeparatedGluing

section props2
variable [QuasiCompact u₀] [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀]
  [QuasiCompact v₀] [QuasiSeparated v₀] [LocallyOfFinitePresentation v₀] [QuasiCompact (ia ≫ u₀)]

theorem qs : QuasiSeparated (f₀ u₀ v₀ ia ib hab) := by
  haveI hU : QuasiSeparated (iU ia ib ≫ f₀ u₀ v₀ ia ib hab) := by rw [leftInclusion_comp_gluedStructureMap]; infer_instance
  haveI hV : QuasiSeparated (iV ia ib ≫ f₀ u₀ v₀ ia ib hab) := by rw [rightInclusion_comp_gluedStructureMap]; infer_instance
  apply QuasiSeparatedGluing.quasiSeparated_glue (f₀ u₀ v₀ ia ib hab) (iU ia ib) (iV ia ib) (range_union ia ib)
    ia ib (isPullback_charts ia ib)

  haveI : QuasiSeparated (pullback.fst (iU ia ib ≫ f₀ u₀ v₀ ia ib hab) (iV ia ib ≫ f₀ u₀ v₀ ia ib hab) ≫
      (iU ia ib ≫ f₀ u₀ v₀ ia ib hab)) := inferInstance
  haveI : QuasiCompact (pullback.lift ia ib
      (by rw [← Category.assoc, (isPullback_charts ia ib).w, Category.assoc]) ≫
      pullback.fst (iU ia ib ≫ f₀ u₀ v₀ ia ib hab) (iV ia ib ≫ f₀ u₀ v₀ ia ib hab) ≫
      (iU ia ib ≫ f₀ u₀ v₀ ia ib hab)) := by
    rw [pullback.lift_fst_assoc, leftInclusion_comp_gluedStructureMap]; infer_instance
  exact QuasiCompact.of_comp _ (pullback.fst (iU ia ib ≫ f₀ u₀ v₀ ia ib hab) (iV ia ib ≫ f₀ u₀ v₀ ia ib hab) ≫
      (iU ia ib ≫ f₀ u₀ v₀ ia ib hab))

end props2

section compare
variable {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A))
  {U V W : Scheme.{u}} (jU : U ⟶ X) (jV : V ⟶ X) [IsOpenImmersion jU] [IsOpenImmersion jV]
  (hcov : Set.range jU.base ∪ Set.range jV.base = Set.univ)
  (kU : W ⟶ U) (kV : W ⟶ V) (hW : IsPullback kU kV jU jV)
  (πU : U ⟶ U₀) (πV : V ⟶ V₀) (πW : W ⟶ W₀) (hWU : IsPullback kU πW πU ia) (hWV : IsPullback kV πW πV ib)

noncomputable def coverX : X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun t => bif t then U else V)
    (fun t => match t with
      | true => jU
      | false => jV)
    (fun x => by
      have hx : x ∈ Set.range jU.base ∪ Set.range jV.base := by rw [hcov]; trivial
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩)
    (fun t => by
      cases t
      · show IsOpenImmersion jV; infer_instance
      · show IsOpenImmersion jU; infer_instance)

include hWU hWV in
theorem projections_agree_on_overlap : kU ≫ πU ≫ iU ia ib = kV ≫ πV ≫ iV ia ib := by
  rw [← Category.assoc, hWU.w, ← Category.assoc, hWV.w, Category.assoc, Category.assoc, gluingInclusions_comm]

noncomputable def π : X ⟶ X₀ ia ib :=
  Scheme.Cover.glueMorphisms (coverX jU jV hcov)
    (fun t => match t with
      | true => πU ≫ iU ia ib
      | false => πV ≫ iV ia ib)
    (by
      rintro (_ | _) (_ | _)
      · show pullback.fst jV jV ≫ πV ≫ iV ia ib = pullback.snd jV jV ≫ πV ≫ iV ia ib
        rw [fst_eq_snd_of_mono_eq]
      · show pullback.fst jV jU ≫ πV ≫ iV ia ib = pullback.snd jV jU ≫ πU ≫ iU ia ib
        rw [← cancel_epi hW.flip.isoPullback.hom]
        simp only [← Category.assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
        simp only [Category.assoc]
        exact (projections_agree_on_overlap ia ib kU kV πU πV πW hWU hWV).symm
      · show pullback.fst jU jV ≫ πU ≫ iU ia ib = pullback.snd jU jV ≫ πV ≫ iV ia ib
        rw [← cancel_epi hW.isoPullback.hom]
        simp only [← Category.assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
        simp only [Category.assoc]
        exact projections_agree_on_overlap ia ib kU kV πU πV πW hWU hWV
      · show pullback.fst jU jU ≫ πU ≫ iU ia ib = pullback.snd jU jU ≫ πU ≫ iU ia ib
        rw [fst_eq_snd_of_mono_eq])

theorem leftInclusion_comp_gluedProjection : jU ≫ π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV = πU ≫ iU ia ib :=
  Scheme.Cover.ι_glueMorphisms (coverX jU jV hcov) _ _ true

theorem rightInclusion_comp_gluedProjection : jV ≫ π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV = πV ≫ iV ia ib :=
  Scheme.Cover.ι_glueMorphisms (coverX jU jV hcov) _ _ false

variable (hU : IsPullback πU (jU ≫ g) u₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
  (hV : IsPullback πV (jV ≫ g) v₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))

local notation "ιR" => Spec.map (CommRingCat.ofHom (algebraMap R A))
local notation "PI" => π ia ib jU jV hcov kU kV hW πU πV πW hWU hWV

include hU hV in
theorem π_f₀ : PI ≫ f₀ u₀ v₀ ia ib hab = g ≫ ιR := by
  apply Scheme.Cover.hom_ext (coverX jU jV hcov)
  rintro (_ | _)
  · show jV ≫ PI ≫ f₀ u₀ v₀ ia ib hab = jV ≫ g ≫ ιR
    rw [← Category.assoc, rightInclusion_comp_gluedProjection, Category.assoc, rightInclusion_comp_gluedStructureMap, hV.w, Category.assoc]
  · show jU ≫ PI ≫ f₀ u₀ v₀ ia ib hab = jU ≫ g ≫ ιR
    rw [← Category.assoc, leftInclusion_comp_gluedProjection, Category.assoc, leftInclusion_comp_gluedStructureMap, hU.w, Category.assoc]

omit hU hV

theorem preimage_proj_opensRange_inl : PI ⁻¹ᵁ (iU ia ib).opensRange = jU.opensRange := by
  ext x
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hx : x ∈ Set.range jU.base ∪ Set.range jV.base := by rw [hcov]; trivial
    rcases hx with ⟨y, hy⟩ | ⟨y, rfl⟩
    · exact ⟨y, hy⟩
    ·
      have h1 : (iV ia ib).base (πV.base y) ∈ (iU ia ib).opensRange := by
        refine ⟨x₀, ?_⟩
        rw [hx₀]
        change (jV ≫ PI).base y = (πV ≫ iV ia ib).base y
        rw [rightInclusion_comp_gluedProjection]
      have h2 : πV.base y ∈ ib.opensRange := by
        have := preimage_inr_opensRange_inl ia ib
        rw [← this]
        exact h1
      obtain ⟨w₀, hw₀⟩ := h2
      have h3 : y ∈ Set.range kV.base := by
        rw [show kV = hWV.isoPullback.hom ≫ pullback.fst πV ib from (hWV.isoPullback_hom_fst).symm,
          Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.mpr (show Function.Surjective hWV.isoPullback.hom.base from hWV.isoPullback.hom.homeomorph.surjective), Set.image_univ,
          Scheme.Pullback.range_fst]
        exact ⟨w₀, hw₀⟩
      obtain ⟨w, rfl⟩ := h3
      refine ⟨kU.base w, ?_⟩
      change (kU ≫ jU).base w = (kV ≫ jV).base w
      rw [hW.w]
  · rintro ⟨y, rfl⟩
    refine ⟨πU.base y, ?_⟩
    change (πU ≫ iU ia ib).base y = (jU ≫ PI).base y
    rw [leftInclusion_comp_gluedProjection]

theorem preimage_proj_opensRange_inr : PI ⁻¹ᵁ (iV ia ib).opensRange = jV.opensRange := by
  ext x
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hx : x ∈ Set.range jU.base ∪ Set.range jV.base := by rw [hcov]; trivial
    rcases hx with ⟨y, rfl⟩ | ⟨y, hy⟩
    · have h1 : (iU ia ib).base (πU.base y) ∈ (iV ia ib).opensRange := by
        refine ⟨x₀, ?_⟩
        rw [hx₀]
        change (jU ≫ PI).base y = (πU ≫ iU ia ib).base y
        rw [leftInclusion_comp_gluedProjection]
      have h2 : πU.base y ∈ ia.opensRange := by
        obtain ⟨v₁, hv₁⟩ := h1

        have := (Scheme.IsLocallyDirected.ι_eq_ι_iff (F ia ib) (i := some false) (j := some true)
          (xi := v₁) (xj := πU.base y)).mp hv₁
        obtain ⟨k, fi, fj, w, h1', h2'⟩ := this
        revert fi fj w h1' h2'
        rcases k with _ | _ | _ <;> intro fi fj w h1' h2'
        · have : fj = WidePushoutShape.Hom.init true := Subsingleton.elim _ _
          subst this
          exact ⟨w, h2'⟩
        · exact nomatch fj
        · exact nomatch fi
      obtain ⟨w₀, hw₀⟩ := h2
      have h3 : y ∈ Set.range kU.base := by
        rw [show kU = hWU.isoPullback.hom ≫ pullback.fst πU ia from (hWU.isoPullback_hom_fst).symm,
          Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.mpr (show Function.Surjective hWU.isoPullback.hom.base from hWU.isoPullback.hom.homeomorph.surjective), Set.image_univ,
          Scheme.Pullback.range_fst]
        exact ⟨w₀, hw₀⟩
      obtain ⟨w, rfl⟩ := h3
      refine ⟨kV.base w, ?_⟩
      change (kV ≫ jV).base w = (kU ≫ jU).base w
      rw [hW.w]
    · exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    refine ⟨πV.base y, ?_⟩
    change (πV ≫ iV ia ib).base y = (jV ≫ PI).base y
    rw [rightInclusion_comp_gluedProjection]

theorem sqU : IsPullback πU jU (iU ia ib) PI :=
  IsOpenImmersion.isPullback πU jU (iU ia ib) PI (leftInclusion_comp_gluedProjection ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)
    (preimage_proj_opensRange_inl ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)

theorem sqV : IsPullback πV jV (iV ia ib) PI :=
  IsOpenImmersion.isPullback πV jV (iV ia ib) PI (rightInclusion_comp_gluedProjection ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)
    (preimage_proj_opensRange_inr ia ib jU jV hcov kU kV hW πU πV πW hWU hWV)

noncomputable def coverX₀ : (X₀ ia ib).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun t => bif t then U₀ else V₀)
    (fun t => match t with
      | true => iU ia ib
      | false => iV ia ib)
    (fun x => by
      rcases cover ia ib x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩)
    (fun t => by
      cases t
      · show IsOpenImmersion (iV ia ib); infer_instance
      · show IsOpenImmersion (iU ia ib); infer_instance)

end compare

end TwoOpenGlue
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isPullback_glue_of_isPullback_of_isOpenImmersion.TwoOpenGlue"

open TwoOpenGlue in
theorem solution
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {U₀ V₀ W₀ : Scheme.{u}} (u₀ : U₀ ⟶ Spec (CommRingCat.of R)) (v₀ : V₀ ⟶ Spec (CommRingCat.of R))
    (a : W₀ ⟶ U₀) (b : W₀ ⟶ V₀) [IsOpenImmersion a] [IsOpenImmersion b] (hab : a ≫ u₀ = b ≫ v₀)
    [QuasiCompact u₀] [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀]
    [QuasiCompact v₀] [QuasiSeparated v₀] [LocallyOfFinitePresentation v₀] [QuasiCompact (a ≫ u₀)]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A))
    {U V W : Scheme.{u}} (jU : U ⟶ X) (jV : V ⟶ X) [IsOpenImmersion jU] [IsOpenImmersion jV]
    (hcov : Set.range jU.base ∪ Set.range jV.base = Set.univ)
    (kU : W ⟶ U) (kV : W ⟶ V) (hW : IsPullback kU kV jU jV)
    (πU : U ⟶ U₀) (hU : IsPullback πU (jU ≫ g) u₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (πV : V ⟶ V₀) (hV : IsPullback πV (jV ≫ g) v₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (πW : W ⟶ W₀) (hWU : IsPullback kU πW πU a) (hWV : IsPullback kV πW πV b) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of R)) (π : X ⟶ X₀) (iU : U₀ ⟶ X₀) (iV : V₀ ⟶ X₀),
      IsOpenImmersion iU ∧ IsOpenImmersion iV ∧ iU ≫ f₀ = u₀ ∧ iV ≫ f₀ = v₀ ∧ a ≫ iU = b ≫ iV ∧
      Set.range iU.base ∪ Set.range iV.base = Set.univ ∧ IsPullback a b iU iV ∧
      πU ≫ iU = jU ≫ π ∧ πV ≫ iV = jV ≫ π ∧
      QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧ LocallyOfFinitePresentation f₀ ∧
      IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  classical
  let X0 := X₀ a b
  let PI := TwoOpenGlue.π a b jU jV hcov kU kV hW πU πV πW hWU hWV
  have hπf : PI ≫ f₀ u₀ v₀ a b hab = g ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    π_f₀ u₀ v₀ a b hab g jU jV hcov kU kV hW πU πV πW hWU hWV hU hV
  refine ⟨X₀ a b, f₀ u₀ v₀ a b hab, PI, iU a b, iV a b, inferInstance, inferInstance, leftInclusion_comp_gluedStructureMap u₀ v₀ a b hab,
    rightInclusion_comp_gluedStructureMap u₀ v₀ a b hab, gluingInclusions_comm a b, range_union a b, isPullback_charts a b,
    (leftInclusion_comp_gluedProjection a b jU jV hcov kU kV hW πU πV πW hWU hWV).symm, (rightInclusion_comp_gluedProjection a b jU jV hcov kU kV hW πU πV πW hWU hWV).symm,
    qc u₀ v₀ a b hab, qs u₀ v₀ a b hab, lfp u₀ v₀ a b hab, ?_⟩

  apply Scheme.isPullback_of_openCover PI g (f₀ u₀ v₀ a b hab) _ (coverX₀ a b)
  have key : ∀ {U' U₀' : Scheme.{u}} (j : U' ⟶ X) (q : U' ⟶ U₀') (i : U₀' ⟶ X₀ a b)
      (u : U₀' ⟶ Spec (CommRingCat.of R)) (hi : i ≫ f₀ u₀ v₀ a b hab = u)
      (hsq : IsPullback q j i PI)
      (hmod : IsPullback q (j ≫ g) u (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
      IsPullback (pullback.snd PI i) (pullback.fst PI i ≫ g) (i ≫ f₀ u₀ v₀ a b hab)
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    intro U' U₀' j q i u hi hsq hmod
    rw [hi]

    let e := hsq.flip.isoPullback
    have e1 : e.inv ≫ j = pullback.fst PI i := by rw [Iso.inv_comp_eq]; exact (hsq.flip.isoPullback_hom_fst).symm
    have e2 : e.inv ≫ q = pullback.snd PI i := by rw [Iso.inv_comp_eq]; exact (hsq.flip.isoPullback_hom_snd).symm
    have hL : IsPullback e.inv (e.inv ≫ j ≫ g) (j ≫ g) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
    have := hL.paste_horiz hmod
    rw [e2, Category.id_comp, ← Category.assoc, e1] at this
    exact this
  rintro (_ | _)
  · exact key jV πV (iV a b) v₀ (rightInclusion_comp_gluedStructureMap u₀ v₀ a b hab) (sqV a b jU jV hcov kU kV hW πU πV πW hWU hWV) hV
  · exact key jU πU (iU a b) u₀ (leftInclusion_comp_gluedStructureMap u₀ v₀ a b hab) (sqU a b jU jV hcov kU kV hW πU πV πW hWU hWV) hU
end S_AlgebraicGeometry_exists_isPullback_glue_of_isPullback_of_isOpenImmersion
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isPullback_glue_of_isPullback_of_isOpenImmersion
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {U₀ V₀ W₀ : Scheme.{u}} (u₀ : U₀ ⟶ Spec (CommRingCat.of R)) (v₀ : V₀ ⟶ Spec (CommRingCat.of R))
    (a : W₀ ⟶ U₀) (b : W₀ ⟶ V₀) [IsOpenImmersion a] [IsOpenImmersion b] (hab : a ≫ u₀ = b ≫ v₀)
    [QuasiCompact u₀] [QuasiSeparated u₀] [LocallyOfFinitePresentation u₀]
    [QuasiCompact v₀] [QuasiSeparated v₀] [LocallyOfFinitePresentation v₀] [QuasiCompact (a ≫ u₀)]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A))
    {U V W : Scheme.{u}} (jU : U ⟶ X) (jV : V ⟶ X) [IsOpenImmersion jU] [IsOpenImmersion jV]
    (hcov : Set.range jU.base ∪ Set.range jV.base = Set.univ)
    (kU : W ⟶ U) (kV : W ⟶ V) (hW : IsPullback kU kV jU jV)
    (πU : U ⟶ U₀) (hU : IsPullback πU (jU ≫ g) u₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (πV : V ⟶ V₀) (hV : IsPullback πV (jV ≫ g) v₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (πW : W ⟶ W₀) (hWU : IsPullback kU πW πU a) (hWV : IsPullback kV πW πV b) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of R)) (π : X ⟶ X₀) (iU : U₀ ⟶ X₀) (iV : V₀ ⟶ X₀),
      IsOpenImmersion iU ∧ IsOpenImmersion iV ∧ iU ≫ f₀ = u₀ ∧ iV ≫ f₀ = v₀ ∧ a ≫ iU = b ≫ iV ∧
      Set.range iU.base ∪ Set.range iV.base = Set.univ ∧ IsPullback a b iU iV ∧
      πU ≫ iU = jU ≫ π ∧ πV ≫ iV = jV ≫ π ∧
      QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧ LocallyOfFinitePresentation f₀ ∧
      IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isPullback_glue_of_isPullback_of_isOpenImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace UnionModel

variable {A : Type u} [CommRing A]

private noncomputable abbrev _root_.UnionModel.ι (A B : Type u) [CommRing A] [CommRing B] [Algebra B A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B A))

p2m_export "UnionModel" "ι"
omit [CommRing A] in
theorem ι_comp (A : Type u) [CommRing A] (B : Type u) [CommRing B] [Algebra B A] (B' : Type u) [CommRing B'] [Algebra B' A]
    (φ : B →+* B') (hφ : (algebraMap B' A).comp φ = algebraMap B A) :
    ι A B' ≫ Spec.map (CommRingCat.ofHom φ) = ι A B := by
  rw [ι, ι, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]

structure Model (B : Type u) [CommRing B] [Algebra B A] {Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) where
  X₀ : Scheme.{u}
  f₀ : X₀ ⟶ Spec (CommRingCat.of B)
  π : Y ⟶ X₀
  lfp : LocallyOfFinitePresentation f₀
  qc : QuasiCompact f₀
  qs : QuasiSeparated f₀
  sq : IsPullback π gY f₀ (ι A B)

attribute [scoped instance] Model.lfp Model.qc Model.qs

namespace Model

variable {B : Type u} [CommRing B] [Algebra B A] {Y : Scheme.{u}} {gY : Y ⟶ Spec (CommRingCat.of A)}

section map
variable (M : Model B gY) (B' : Type u) [CommRing B'] [Algebra B' A] (φ : B →+* B')
  (hφ : (algebraMap B' A).comp φ = algebraMap B A)

noncomputable def q : pullback M.f₀ (ι A B) ⟶ pullback M.f₀ (Spec.map (CommRingCat.ofHom φ)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ι A B')
    (by rw [pullback.condition, Category.assoc, ι_comp A B B' φ hφ])

@[scoped simp] theorem q_fst : M.q B' φ hφ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
@[scoped simp] theorem q_snd : M.q B' φ hφ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ ι A B' := pullback.lift_snd _ _ _

noncomputable def map : Model B' gY where
  X₀ := pullback M.f₀ (Spec.map (CommRingCat.ofHom φ))
  f₀ := pullback.snd _ _
  π := M.sq.isoPullback.hom ≫ M.q B' φ hφ
  lfp := inferInstance
  qc := inferInstance
  qs := inferInstance
  sq := by
    have h1 : IsPullback (M.q B' φ hφ) (pullback.snd M.f₀ (ι A B))
        (pullback.snd M.f₀ (Spec.map (CommRingCat.ofHom φ))) (ι A B') := by
      refine IsPullback.of_right ?_ (M.q_snd B' φ hφ) (IsPullback.of_hasPullback _ _)
      rw [q_fst, ι_comp A B B' φ hφ]
      exact IsPullback.of_hasPullback _ _
    have h2 : IsPullback M.sq.isoPullback.hom (M.sq.isoPullback.hom ≫ pullback.snd M.f₀ (ι A B))
        (pullback.snd M.f₀ (ι A B)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
    have := h2.paste_horiz h1
    rw [Category.id_comp, IsPullback.isoPullback_hom_snd] at this
    exact this

@[scoped simp] theorem map_X₀ : (M.map B' φ hφ).X₀ = pullback M.f₀ (Spec.map (CommRingCat.ofHom φ)) := rfl
@[scoped simp] theorem map_f₀ : (M.map B' φ hφ).f₀ = pullback.snd _ _ := rfl
theorem map_π : (M.map B' φ hφ).π = M.sq.isoPullback.hom ≫ M.q B' φ hφ := rfl

@[scoped simp] theorem map_π_fst : (M.map B' φ hφ).π ≫ pullback.fst _ _ = M.π := by
  rw [map_π, Category.assoc, q_fst, IsPullback.isoPullback_hom_fst]

@[scoped simp] theorem map_π_snd : (M.map B' φ hφ).π ≫ pullback.snd _ _ = gY ≫ ι A B' := by
  rw [map_π, Category.assoc, q_snd, ← Category.assoc, IsPullback.isoPullback_hom_snd]

theorem map_π_preimage (W₀ : M.X₀.Opens) :
    (M.map B' φ hφ).π ⁻¹ᵁ ((pullback.fst M.f₀ (Spec.map (CommRingCat.ofHom φ))) ⁻¹ᵁ W₀) = M.π ⁻¹ᵁ W₀ := by
  rw [← Scheme.Hom.comp_preimage, map_π_fst]

theorem isCompact_fst_preimage (W₀ : M.X₀.Opens) (hc : IsCompact (W₀ : Set ↥M.X₀)) :
    IsCompact (((pullback.fst M.f₀ (Spec.map (CommRingCat.ofHom φ))) ⁻¹ᵁ W₀ : (M.map B' φ hφ).X₀.Opens) :
      Set ↥(M.map B' φ hφ).X₀) := by
  haveI : QuasiCompact (Spec.map (CommRingCat.ofHom φ)) :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr (inferInstance : CompactSpace _)
  haveI : QuasiCompact (pullback.fst M.f₀ (Spec.map (CommRingCat.ofHom φ))) :=
    MorphismProperty.pullback_fst _ _ ‹_›
  exact QuasiCompact.isCompact_preimage _ W₀.2 hc

end map

section restrictOpen
variable (M : Model B gY) (W₀ : M.X₀.Opens) (hc : IsCompact (W₀ : Set ↥M.X₀))
  {W : Scheme.{u}} (k : W ⟶ Y) [IsOpenImmersion k] (h : M.π ⁻¹ᵁ W₀ = k.opensRange)
  (gW : W ⟶ Spec (CommRingCat.of A)) (hgW : gW = k ≫ gY)

include h in
theorem range_subset : Set.range (k ≫ M.π).base ⊆ Set.range W₀.ι.base := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  show (k ≫ M.π).base w ∈ (W₀ : Set _)
  have : k.base w ∈ k.opensRange := ⟨w, rfl⟩
  rw [← h] at this
  exact this

noncomputable def restrictOpen : Model B gW where
  X₀ := W₀
  f₀ := W₀.ι ≫ M.f₀
  π := IsOpenImmersion.lift W₀.ι (k ≫ M.π) (M.range_subset W₀ k h)
  lfp := inferInstance
  qc := by
    haveI : CompactSpace ↥W₀ := isCompact_iff_compactSpace.mp hc
    exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr ‹_›
  qs := inferInstance
  sq := by
    have top : IsPullback (IsOpenImmersion.lift W₀.ι (k ≫ M.π) (M.range_subset W₀ k h)) k W₀.ι M.π :=
      IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ _).symm (by rw [Scheme.Opens.opensRange_ι]; exact h)
    rw [hgW]
    exact top.paste_vert M.sq

@[scoped simp] theorem restrictOpen_X₀ : (M.restrictOpen W₀ hc k h gW hgW).X₀ = W₀ := rfl
@[scoped simp] theorem restrictOpen_f₀ : (M.restrictOpen W₀ hc k h gW hgW).f₀ = W₀.ι ≫ M.f₀ := rfl
@[scoped simp] theorem restrictOpen_π_ι : (M.restrictOpen W₀ hc k h gW hgW).π ≫ W₀.ι = k ≫ M.π :=
  IsOpenImmersion.lift_fac _ _ _

end restrictOpen

section dock
variable (M : Model B gY)

noncomputable abbrev toStage (T' : Subalgebra B A) : Model ↥T' gY :=
  M.map ↥T' (algebraMap B ↥T') (IsScalarTower.algebraMap_eq B ↥T' A).symm

theorem exists_open (W : Y.Opens) (hW : IsCompact (W : Set ↥Y)) (s : Finset A) :
    ∃ (T' : Subalgebra B A), T'.FG ∧ (↑s : Set A) ⊆ T' ∧
      ∃ W₀ : (M.toStage T').X₀.Opens, IsCompact (W₀ : Set ↥(M.toStage T').X₀) ∧ (M.toStage T').π ⁻¹ᵁ W₀ = W := by
  let e := M.sq.isoPullback
  have hWP : IsCompact ((e.inv ⁻¹ᵁ W : (pullback M.f₀ (ι A B)).Opens) : Set ↥(pullback M.f₀ (ι A B))) :=
    QuasiCompact.isCompact_preimage (f := e.inv) _ W.2 hW
  obtain ⟨T', hT', hs, W₀, hW₀, hq⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_opens_preimage_eq_of_isCompact (A₀ := B) (A := A) M.f₀ (e.inv ⁻¹ᵁ W) hWP s
  refine ⟨T', hT', hs, W₀, hW₀, ?_⟩
  have hq' := hq (M.q ↥T' (algebraMap B ↥T') (IsScalarTower.algebraMap_eq B ↥T' A).symm) (M.q_fst _ _ _)
    (by rw [q_snd]; rfl)
  show (e.hom ≫ M.q ↥T' _ _) ⁻¹ᵁ W₀ = W
  rw [Scheme.Hom.comp_preimage, hq']
  show (e.hom ≫ e.inv) ⁻¹ᵁ W = W
  rw [Iso.hom_inv_id]; rfl

theorem exists_iso (M₁ M₂ : Model B gY) (s : Finset A) :
    ∃ (T' : Subalgebra B A), T'.FG ∧ (↑s : Set A) ⊆ T' ∧
      ∃ e₀ : (M₁.toStage T').X₀ ≅ (M₂.toStage T').X₀,
        e₀.hom ≫ (M₂.toStage T').f₀ = (M₁.toStage T').f₀ ∧ (M₁.toStage T').π ≫ e₀.hom = (M₂.toStage T').π := by
  let e₁ := M₁.sq.isoPullback
  let e₂ := M₂.sq.isoPullback
  let e : pullback M₁.f₀ (ι A B) ≅ pullback M₂.f₀ (ι A B) := e₁.symm ≪≫ e₂
  have he : e.hom ≫ pullback.snd M₂.f₀ _ = pullback.snd M₁.f₀ _ := by
    show (e₁.inv ≫ e₂.hom) ≫ _ = _
    rw [Category.assoc, IsPullback.isoPullback_hom_snd, Iso.inv_comp_eq, IsPullback.isoPullback_hom_snd]
  obtain ⟨T', hT', hs, e₀, he₀, hcomp⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_iso_pullback_of_iso_pullback_of_locallyOfFinitePresentation
      (A₀ := B) (A := A) M₁.f₀ M₂.f₀ e he s
  refine ⟨T', hT', hs, e₀, he₀, ?_⟩
  have hc := hcomp (M₁.q ↥T' (algebraMap B ↥T') (IsScalarTower.algebraMap_eq B ↥T' A).symm)
    (M₂.q ↥T' (algebraMap B ↥T') (IsScalarTower.algebraMap_eq B ↥T' A).symm)
    (M₁.q_fst _ _ _) (by rw [q_snd]; rfl) (M₂.q_fst _ _ _) (by rw [q_snd]; rfl)
  show (e₁.hom ≫ M₁.q ↥T' _ _) ≫ e₀.hom = e₂.hom ≫ M₂.q ↥T' _ _
  rw [Category.assoc, hc]
  show e₁.hom ≫ (e₁.inv ≫ e₂.hom) ≫ _ = _
  rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end dock

section inc
variable (M : Model B gY) (W₀ : M.X₀.Opens) (hc : IsCompact (W₀ : Set ↥M.X₀))
  {W : Scheme.{u}} (k : W ⟶ Y) [IsOpenImmersion k] (h : M.π ⁻¹ᵁ W₀ = k.opensRange)
  (gW : W ⟶ Spec (CommRingCat.of A)) (hgW : gW = k ≫ gY)
  (B' : Type u) [CommRing B'] [Algebra B' A] (φ : B →+* B') (hφ : (algebraMap B' A).comp φ = algebraMap B A)

noncomputable def inc :
    ((M.restrictOpen W₀ hc k h gW hgW).map B' φ hφ).X₀ ⟶ (M.map B' φ hφ).X₀ :=
  (pullbackRightPullbackFstIso M.f₀ (Spec.map (CommRingCat.ofHom φ)) W₀.ι).inv ≫
    pullback.snd W₀.ι (pullback.fst M.f₀ (Spec.map (CommRingCat.ofHom φ)))

scoped instance : IsOpenImmersion (M.inc W₀ hc k h gW hgW B' φ hφ) := by
  unfold inc; infer_instance

@[scoped simp] theorem inc_fst : M.inc W₀ hc k h gW hgW B' φ hφ ≫ pullback.fst M.f₀ (Spec.map (CommRingCat.ofHom φ)) =
    pullback.fst (W₀.ι ≫ M.f₀) (Spec.map (CommRingCat.ofHom φ)) ≫ W₀.ι := by
  rw [inc, Category.assoc, pullbackRightPullbackFstIso_inv_snd_fst]

@[scoped simp] theorem inc_snd : M.inc W₀ hc k h gW hgW B' φ hφ ≫ pullback.snd M.f₀ (Spec.map (CommRingCat.ofHom φ)) =
    pullback.snd (W₀.ι ≫ M.f₀) (Spec.map (CommRingCat.ofHom φ)) := by
  rw [inc, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]

theorem inc_f₀ : M.inc W₀ hc k h gW hgW B' φ hφ ≫ (M.map B' φ hφ).f₀ =
    ((M.restrictOpen W₀ hc k h gW hgW).map B' φ hφ).f₀ :=
  M.inc_snd W₀ hc k h gW hgW B' φ hφ

theorem inc_opensRange : (M.inc W₀ hc k h gW hgW B' φ hφ).opensRange =
    (pullback.fst M.f₀ (Spec.map (CommRingCat.ofHom φ))) ⁻¹ᵁ W₀ := by
  unfold inc
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
  rfl

theorem rmap_π_fst : ((M.restrictOpen W₀ hc k h gW hgW).map B' φ hφ).π ≫
    pullback.fst (W₀.ι ≫ M.f₀) (Spec.map (CommRingCat.ofHom φ)) = (M.restrictOpen W₀ hc k h gW hgW).π :=
  map_π_fst (M.restrictOpen W₀ hc k h gW hgW) B' φ hφ

theorem rmap_π_snd : ((M.restrictOpen W₀ hc k h gW hgW).map B' φ hφ).π ≫
    pullback.snd (W₀.ι ≫ M.f₀) (Spec.map (CommRingCat.ofHom φ)) = gW ≫ ι A B' :=
  map_π_snd (M.restrictOpen W₀ hc k h gW hgW) B' φ hφ

theorem sq_inc : IsPullback k ((M.restrictOpen W₀ hc k h gW hgW).map B' φ hφ).π (M.map B' φ hφ).π
    (M.inc W₀ hc k h gW hgW B' φ hφ) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · apply pullback.hom_ext
    · rw [Category.assoc, map_π_fst, Category.assoc, inc_fst, ← Category.assoc, rmap_π_fst,
        restrictOpen_π_ι]
    · rw [Category.assoc, map_π_snd, Category.assoc, inc_snd, rmap_π_snd, hgW, Category.assoc]
  · rw [inc_opensRange, map_π_preimage, h]

end inc

end Model
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation.UnionModel.Model"

end UnionModel
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation.UnionModel.Model FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation.UnionModel"

open UnionModel UnionModel.Model in
theorem solution
    {A₀ R A : Type u} [CommRing A₀] [CommRing R] [CommRing A] [Algebra A₀ R] [Algebra R A] [Algebra A₀ A]
    [IsScalarTower A₀ R A] [Algebra.FiniteType A₀ R]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A))
    [QuasiCompact g] [QuasiSeparated g] [LocallyOfFinitePresentation g]
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (hUc : IsCompact (U : Set ↥X)) (hVc : IsCompact (V : Set ↥X))
    (hU : ∀ SS : Finset A, ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑SS : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
        ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : (U : Scheme.{u}) ⟶ X₀),
          LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
          IsPullback π (U.ι ≫ g) f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))))
    (hV : ∀ SS : Finset A, ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑SS : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
        ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : (V : Scheme.{u}) ⟶ X₀),
          LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
          IsPullback π (V.ι ≫ g) f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))))
    (SS : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑SS : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
        ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
          LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
          IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  classical
  haveI : QuasiSeparatedSpace ↥X := (HasAffineProperty.iff_of_isAffine (P := @QuasiSeparated) (f := g)).mp inferInstance

  obtain ⟨T₁, hT₁, hSS₁, hR₁, X₁, f₁, π₁, l₁, c₁, s₁, sq₁⟩ := hU SS
  obtain ⟨t₁, ht₁⟩ := hT₁
  obtain ⟨T₂, hT₂, hSS₂, hR₂, X₂, f₂, π₂, l₂, c₂, s₂, sq₂⟩ := hV (SS ∪ t₁)
  have h12 : T₁ ≤ T₂ := by
    rw [← ht₁]
    exact Algebra.adjoin_le fun a ha => hSS₂ (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp ha)))
  have hSS : (↑SS : Set A) ⊆ T₂ := fun a ha => hSS₂ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp ha)))
  let MU₁ : Model ↥T₁ (U.ι ≫ g) := ⟨X₁, f₁, π₁, l₁, c₁, s₁, sq₁⟩
  let MV₂ : Model ↥T₂ (V.ι ≫ g) := ⟨X₂, f₂, π₂, l₂, c₂, s₂, sq₂⟩
  let MU₂ : Model ↥T₂ (U.ι ≫ g) := MU₁.map ↥T₂ (Subalgebra.inclusion h12).toRingHom (RingHom.ext fun x => rfl)

  have hUV' : IsCompact ((U : Set ↥X) ∩ (V : Set ↥X)) := IsCompact.inter_of_isOpen hUc hVc U.2 V.2
  have hWU : IsCompact ((U.ι ⁻¹ᵁ V : (U : Scheme.{u}).Opens) : Set ↥(U : Scheme.{u})) := by
    have h2 := Topology.IsInducing.isCompact_preimage' U.ι.isOpenEmbedding.isInducing hUV'
      (by rw [Scheme.Opens.range_ι]; exact Set.inter_subset_left)
    convert h2 using 1
    ext x
    exact ⟨fun h => ⟨Scheme.Opens.range_ι U ▸ Set.mem_range_self x, h⟩, fun h => h.2⟩
  have hWV : IsCompact ((V.ι ⁻¹ᵁ U : (V : Scheme.{u}).Opens) : Set ↥(V : Scheme.{u})) := by
    have h2 := Topology.IsInducing.isCompact_preimage' V.ι.isOpenEmbedding.isInducing hUV'
      (by rw [Scheme.Opens.range_ι]; exact Set.inter_subset_right)
    convert h2 using 1
    ext x
    exact ⟨fun h => ⟨h, Scheme.Opens.range_ι V ▸ Set.mem_range_self x⟩, fun h => h.1⟩

  obtain ⟨T₃', hT₃', -, W₀U, hW₀U, hpreU⟩ := MU₂.exists_open (U.ι ⁻¹ᵁ V) hWU ∅
  obtain ⟨hT₃, h23⟩ := Subalgebra.fg_restrictScalars_and_le_of_fg T₂ hT₂ T₃' hT₃'
  let T₃ : Subalgebra A₀ A := T₃'.restrictScalars A₀
  let MU₃ : Model ↥T₃ (U.ι ≫ g) := MU₂.toStage T₃'
  let MV₃ : Model ↥T₃ (V.ι ≫ g) := MV₂.toStage T₃'

  obtain ⟨T₄', hT₄', -, W₀V, hW₀V, hpreV⟩ := MV₃.exists_open (V.ι ⁻¹ᵁ U) hWV ∅
  obtain ⟨hT₄, h34⟩ := Subalgebra.fg_restrictScalars_and_le_of_fg T₃ hT₃ T₄' hT₄'
  let T₄ : Subalgebra A₀ A := T₄'.restrictScalars A₀
  let MU₄ : Model ↥T₄ (U.ι ≫ g) := MU₃.toStage T₄'
  let MV₄ : Model ↥T₄ (V.ι ≫ g) := MV₃.toStage T₄'
  let W₀U₄ : MU₄.X₀.Opens := (pullback.fst MU₃.f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T₃ ↥T₄')))) ⁻¹ᵁ W₀U
  have hW₀U₄ : IsCompact (W₀U₄ : Set ↥MU₄.X₀) := MU₃.isCompact_fst_preimage _ _ _ W₀U hW₀U
  have hpreU₄ : MU₄.π ⁻¹ᵁ W₀U₄ = U.ι ⁻¹ᵁ V := by rw [← hpreU]; exact MU₃.map_π_preimage _ _ _ W₀U

  let kU := pullback.fst U.ι V.ι
  let kV := pullback.snd U.ι V.ι
  let gW : pullback U.ι V.ι ⟶ Spec (CommRingCat.of A) := kU ≫ U.ι ≫ g
  have hkU : MU₄.π ⁻¹ᵁ W₀U₄ = (pullback.fst U.ι V.ι).opensRange := by
    rw [hpreU₄, Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
  have hkV : MV₄.π ⁻¹ᵁ W₀V = (pullback.snd U.ι V.ι).opensRange := by
    rw [hpreV, Scheme.Hom.opensRange_pullbackSnd, Scheme.Opens.opensRange_ι]
  have hgW : gW = kV ≫ V.ι ≫ g := by
    show pullback.fst U.ι V.ι ≫ U.ι ≫ g = pullback.snd U.ι V.ι ≫ V.ι ≫ g
    rw [← Category.assoc, pullback.condition, Category.assoc]
  let MWU : Model ↥T₄ gW := MU₄.restrictOpen W₀U₄ hW₀U₄ kU hkU gW rfl
  let MWV : Model ↥T₄ gW := MV₄.restrictOpen W₀V hW₀V kV hkV gW hgW

  obtain ⟨T₅', hT₅', -, e₀, he₀f, he₀π⟩ := Model.exists_iso MWU MWV ∅
  obtain ⟨hT₅, h45⟩ := Subalgebra.fg_restrictScalars_and_le_of_fg T₄ hT₄ T₅' hT₅'
  let T₅ : Subalgebra A₀ A := T₅'.restrictScalars A₀
  let MU₅ : Model ↥T₅ (U.ι ≫ g) := MU₄.toStage T₅'
  let MV₅ : Model ↥T₅ (V.ι ≫ g) := MV₄.toStage T₅'
  let MWU₅ : Model ↥T₅ gW := MWU.toStage T₅'
  let MWV₅ : Model ↥T₅ gW := MWV.toStage T₅'
  let incU := MU₄.inc W₀U₄ hW₀U₄ kU hkU gW rfl ↥T₅' (algebraMap ↥T₄ ↥T₅')
    (IsScalarTower.algebraMap_eq ↥T₄ ↥T₅' A).symm
  let incV := MV₄.inc W₀V hW₀V kV hkV gW hgW ↥T₅' (algebraMap ↥T₄ ↥T₅')
    (IsScalarTower.algebraMap_eq ↥T₄ ↥T₅' A).symm
  have e1 : incU ≫ MU₅.f₀ = MWU₅.f₀ := MU₄.inc_f₀ W₀U₄ hW₀U₄ kU hkU gW rfl ↥T₅' _ _
  have e2 : incV ≫ MV₅.f₀ = MWV₅.f₀ := MV₄.inc_f₀ W₀V hW₀V kV hkV gW hgW ↥T₅' _ _
  have hab : incU ≫ MU₅.f₀ = (e₀.hom ≫ incV) ≫ MV₅.f₀ := by
    rw [Category.assoc, e1, e2]
    exact he₀f.symm
  haveI : QuasiCompact (incU ≫ MU₅.f₀) := by rw [e1]; exact MWU₅.qc
  have hcov : Set.range U.ι.base ∪ Set.range V.ι.base = Set.univ := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, ← TopologicalSpace.Opens.coe_sup, hUV]; rfl
  have hWU₅ : IsPullback kU MWU₅.π MU₅.π incU := MU₄.sq_inc W₀U₄ hW₀U₄ kU hkU gW rfl ↥T₅' _ _
  have hWV₅' : IsPullback kV MWV₅.π MV₅.π incV := MV₄.sq_inc W₀V hW₀V kV hkV gW hgW ↥T₅' _ _
  have hWV₅ : IsPullback kV MWU₅.π MV₅.π (e₀.hom ≫ incV) := by
    refine IsPullback.of_iso hWV₅' (Iso.refl _) (Iso.refl _) e₀.symm (Iso.refl _) (by simp) ?_ (by simp) (by simp)
    rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, ← he₀π, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨X₀, f₀, π, iU, iV, -, -, -, -, -, -, -, -, -, hqc, hqs, hlfp, hsq⟩ :=
    AlgebraicGeometry.exists_isPullback_glue_of_isPullback_of_isOpenImmersion (R := ↥T₅) (A := A)
      MU₅.f₀ MV₅.f₀ incU (e₀.hom ≫ incV) hab g U.ι V.ι hcov kU kV (IsPullback.of_hasPullback U.ι V.ι)
      MU₅.π MU₅.sq MV₅.π MV₅.sq MWU₅.π hWU₅ hWV₅
  refine ⟨T₅, hT₅, fun a ha => h45 (h34 (h23 (hSS ha))), fun a ha => h45 (h34 (h23 (hR₂ ha))),
    X₀, f₀, π, hlfp, hqc, hqs, hsq⟩
end S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation
    {A₀ R A : Type u} [CommRing A₀] [CommRing R] [CommRing A] [Algebra A₀ R] [Algebra R A] [Algebra A₀ A]
    [IsScalarTower A₀ R A] [Algebra.FiniteType A₀ R]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A))
    [QuasiCompact g] [QuasiSeparated g] [LocallyOfFinitePresentation g]
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (hUc : IsCompact (U : Set ↥X)) (hVc : IsCompact (V : Set ↥X))
    (hU : ∀ SS : Finset A, ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑SS : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
        ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : (U : Scheme.{u}) ⟶ X₀),
          LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
          IsPullback π (U.ι ≫ g) f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))))
    (hV : ∀ SS : Finset A, ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑SS : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
        ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : (V : Scheme.{u}) ⟶ X₀),
          LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
          IsPullback π (V.ι ≫ g) f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))))
    (SS : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑SS : Set A) ⊆ T ∧ Set.range (algebraMap R A) ⊆ T ∧
        ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
          LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
          IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace FinitePresentationModels

def HasModels (A₀ : Type u) [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) : Prop :=
  ∀ SS : Finset A, ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑SS : Set A) ⊆ T ∧
    Set.range (algebraMap A₀ A) ⊆ T ∧
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : Y ⟶ X₀),
      LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
      IsPullback π h f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A)))

variable {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]

theorem hasModels_of_iso {Y Y' : Scheme.{u}} {h : Y ⟶ Spec (CommRingCat.of A)}
    (hh : HasModels A₀ h) (e : Y' ≅ Y) {h' : Y' ⟶ Spec (CommRingCat.of A)} (w : e.hom ≫ h = h') :
    HasModels A₀ h' := by
  intro SS
  obtain ⟨T, hT, hs, hr, X₀, f₀, π, h1, h2, h3, hpb⟩ := hh SS
  refine ⟨T, hT, hs, hr, X₀, f₀, e.hom ≫ π, h1, h2, h3, ?_⟩
  subst w
  exact hpb.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

theorem hasModels_of_isAffine {Y : Scheme.{u}} [IsAffine Y] (h : Y ⟶ Spec (CommRingCat.of A))
    [LocallyOfFinitePresentation h] : HasModels A₀ h := by
  intro SS
  obtain ⟨T, hT, hs, hr, X₀, f₀, π, -, h1, h2, h3, hpb⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isPullback_of_isAffine_of_locallyOfFinitePresentation
      (A₀ := A₀) (R := A₀) (A := A) h SS
  exact ⟨T, hT, hs, hr, X₀, f₀, π, h1, h2, h3, hpb⟩

theorem hasModels_of_sup {Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A))
    [QuasiCompact gZ] [QuasiSeparated gZ] [LocallyOfFinitePresentation gZ]
    (U V : Z.Opens) (hUV : U ⊔ V = ⊤) (hUc : IsCompact (U : Set Z)) (hVc : IsCompact (V : Set Z))
    (hU : HasModels A₀ (U.ι ≫ gZ)) (hV : HasModels A₀ (V.ι ≫ gZ)) : HasModels A₀ gZ := by
  intro SS
  exact AlgebraicGeometry.exists_fg_subalgebra_isPullback_of_iSup_eq_top_of_locallyOfFinitePresentation
    (A₀ := A₀) (R := A₀) (A := A) gZ U V hUV hUc hVc hU hV SS

theorem isCompact_preimage_ι {X : Scheme.{u}} {S V : X.Opens} (hSV : S ≤ V)
    (hS : IsCompact (S : Set X)) :
    IsCompact ((V.ι ⁻¹ᵁ S : V.toScheme.Opens) : Set V) := by
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  haveI : CompactSpace ↥(V.ι ⁻¹ᵁ S) :=
    QuasiCompact.compactSpace_of_compactSpace (Scheme.Opens.isoOfLE hSV).hom
  exact isCompact_iff_compactSpace.mpr ‹_›

theorem main {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [QuasiCompact g]
    [QuasiSeparated g] [LocallyOfFinitePresentation g] : HasModels A₀ g := by
  have key : ∀ S : X.Opens, IsCompact (S : Set X) → HasModels A₀ (S.ι ≫ g) := by
    intro S hS
    refine compact_open_induction_on (P := fun S : X.Opens => HasModels A₀ (S.ι ≫ g)) S hS ?_ ?_
    · haveI : IsAffine ((⊥ : X.Opens) : Scheme.{u}) := isAffineOpen_bot X
      exact hasModels_of_isAffine _
    · intro S hS U hPS
      have hS' : IsCompact (S : Set X) := hS
      have hPS' : HasModels A₀ (S.ι ≫ g) := hPS
      show HasModels A₀ ((S ⊔ ↑U).ι ≫ g)
      haveI : CompactSpace ↥((S ⊔ ↑U : X.Opens) : Scheme.{u}) :=
        isCompact_iff_compactSpace.mp (hS'.union U.2.isCompact)
      haveI : IsAffine ((U : X.Opens) : Scheme.{u}) := U.2
      refine hasModels_of_sup ((S ⊔ ↑U).ι ≫ g) ((S ⊔ ↑U).ι ⁻¹ᵁ S) ((S ⊔ ↑U).ι ⁻¹ᵁ ↑U)
        (by rw [← Scheme.Hom.preimage_sup, Scheme.Opens.ι_preimage_self])
        (isCompact_preimage_ι le_sup_left hS') (isCompact_preimage_ι le_sup_right U.2.isCompact)
        ?_ ?_
      · exact hasModels_of_iso hPS' (Scheme.Opens.isoOfLE (le_sup_left : S ≤ S ⊔ ↑U))
          (by rw [← Category.assoc, Scheme.Opens.isoOfLE_hom_ι, Category.assoc])
      · exact hasModels_of_iso (hasModels_of_isAffine ((U : X.Opens).ι ≫ g))
          (Scheme.Opens.isoOfLE (le_sup_right : (U : X.Opens) ≤ S ⊔ ↑U))
          (by rw [← Category.assoc, Scheme.Opens.isoOfLE_hom_ι, Category.assoc])
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g
  have htop : HasModels A₀ ((⊤ : X.Opens).ι ≫ g) :=
    key ⊤ (by rw [TopologicalSpace.Opens.coe_top]; exact isCompact_univ)
  exact hasModels_of_iso htop X.topIso.symm
    (by rw [Iso.symm_hom, ← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp])

end FinitePresentationModels

theorem solution {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFinitePresentation g] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  obtain ⟨T, hT, hs, -, X₀, f₀, π, h1, h2, h3, hpb⟩ := FinitePresentationModels.main (A₀ := A₀) g s
  exact ⟨T, hT, hs, X₀, f₀, π, h1, h2, h3, hpb⟩
end S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFinitePresentation g] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation.solution
end
