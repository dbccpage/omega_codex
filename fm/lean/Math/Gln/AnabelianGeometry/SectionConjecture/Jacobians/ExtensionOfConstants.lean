import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.ConstantsFieldTheory

set_option autoImplicit false

namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms ProPGrothendieck.FW Constants

theorem epi_spec {L M : Type} [Field L] [Field M] (f : L →+* M) : Epi (spec f) := by
  have : Flat (spec f) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField L) _
  have : Surjective (spec f) := ⟨fun x => ⟨default, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem descend_point {L M : Type} [Field L] [Field M] [Algebra L M] [IsGalois L M] {X : Scheme.{0}} (x : Spec (.of M) ⟶ X)
    (h : ∀ t : Gal(M/L), spec (t : M →+* M) ≫ x = x) : ∃ y : Spec (.of L) ⟶ X, spec (algebraMap L M) ≫ y = x := by
  obtain ⟨⟨p, f⟩, rfl⟩ := (Scheme.SpecToEquivOfField M X).symm.surjective x
  have hf (a) : f.hom a ∈ (algebraMap L M).range := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun t => by
    have e : (spec (t : M →+* M) ≫ Spec.map f) ≫ X.fromSpecResidueField p = Spec.map f ≫ X.fromSpecResidueField p :=
      (Category.assoc ..).trans (h t)
    rw [cancel_mono, ← Spec.map_comp, Spec.map_inj] at e
    exact congr(($e).hom a)
  choose g hg using hf
  have inj := (algebraMap L M).injective
  let g' : X.residueField p →+* L :=
    { toFun := g
      map_one' := inj (by rw [hg, map_one, map_one])
      map_mul' := fun a b => inj (by rw [map_mul, hg, hg, hg, map_mul])
      map_zero' := inj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [map_add, hg, hg, hg, map_add]) }
  refine ⟨Spec.map (CommRingCat.ofHom g') ≫ X.fromSpecResidueField p, ?_⟩
  change _ = Spec.map f ≫ X.fromSpecResidueField p
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  exact hg a

theorem constants : StConstants where
  point K L M _ _ _ _ _ _ _ X := by
    have := epi_spec (algebraMap L M)
    refine ⟨fun c c' e => Over.OverMorphism.ext ((cancel_epi (spec (algebraMap L M))).mp congr(($e).left)), fun x _ h => ?_⟩
    obtain ⟨y, hy⟩ := descend_point x.left h
    refine ⟨Over.homMk y ((cancel_epi (spec (algebraMap L M))).mp ?_), Over.OverMorphism.ext hy⟩
    refine ((Category.assoc ..).symm.trans (congrArg (· ≫ X.hom) hy)).trans ((Over.w x).trans ?_)
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  pushout K κ F₀ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    classical
    rintro ⟨⟨S, hS⟩, h1⟩
    have hJ : IntermediateField.adjoin κ (S.image (algebraMap F₀ F) : Set F) = ⊤ := by
      rw [Finset.coe_image]
      exact adjoin_image (K := K) hS
    have := Algebra.IsPushout.isAlgebraic K κ F₀ F
    have := normal (K := K) (κ := κ) (F₀ := F₀) (F := F)
    have : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap K F₀).injective
    have fix (t : RingAut F) (h : ∀ z, t (algebraMap F₀ F z) = algebraMap F₀ F z) : ∀ z ∈ S.image (algebraMap F₀ F), t z = z :=
      Finset.forall_mem_image.mpr fun z _ => h z
    refine ⟨⟨⟨_, hJ⟩, (trdeg_eq (K := K) (F₀ := F₀)).trans h1⟩, ⟨⟩, ⟨_, hJ, fun σ => ?_, fun t => ⟨?_, fun h => ?_⟩⟩, fun V res => ?_⟩
    · obtain ⟨t, h, h'⟩ := exists_lift (F₀ := F₀) (F := F) σ
      exact ⟨t, h, fix t h'⟩
    · rintro ⟨σ, h, h'⟩
      exact fixes hS t σ h fun z hz => h' _ (Finset.mem_image_of_mem _ hz)
    · obtain ⟨σ, h'⟩ := exists_restrict (K := K) (κ := κ) t h
      exact ⟨σ, h', fix t h⟩
    · obtain ⟨W, hW⟩ := exists_comap_eq (algebraMap F₀ F) V.1
      have hK (c : K) : algebraMap K F c ∈ W := by
        rw [IsScalarTower.algebraMap_apply K F₀ F, ← ValuationSubring.mem_comap, hW]
        exact V.2.1 c
      have hκ (c : κ) : algebraMap κ F c ∈ W := mem_of_isIntegral W hK (Algebra.IsIntegral.isIntegral (R := K) c).algebraMap
      have hT : W ≠ ⊤ := fun e => V.2.2 (top_unique fun z _ => by
        rw [← hW, ValuationSubring.mem_comap, e]
        trivial)
      exact ⟨⟨W, hκ, hT⟩, hW, fun W' hW' => Subtype.ext
        (le_antisymm (place_le _ _ W'.2.1 hκ V.1 hW' hW res) (place_le _ _ hκ W'.2.1 V.1 hW hW' res))⟩

end SectionsAndComplements.Jac
