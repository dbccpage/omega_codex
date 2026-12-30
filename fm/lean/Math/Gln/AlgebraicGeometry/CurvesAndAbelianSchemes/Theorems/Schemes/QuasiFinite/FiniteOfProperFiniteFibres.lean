import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.MappingProperty
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
section
namespace FermatProofs.S_AlgebraicGeometry_isFinite_of_finite_setOf_exists_section_of_isAlgClosed

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f]
    (hfin : {x : X | ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint k) = x}.Finite) :
    IsFinite f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hsub : closedPoints X ⊆
      {x : X | ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint k) = x} :=
    fun x hx => ⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx,
      pointOfClosedPoint_apply f x hx _⟩
  have : DiscreteTopology X := JacobsonSpace.discreteTopology (hfin.subset hsub)
  have : Finite X :=
    Set.finite_univ_iff.mp (closedPoints_eq_univ (X := X) ▸ hfin.subset hsub)
  have hqf : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton f fun _ => Set.toFinite _
  have hq : RingHom.QuasiFinite (f.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyQuasiFinite)).mp hqf
  refine (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mpr ⟨inferInstance, ?_⟩
  have : IsArtinianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.isArtinianRing
  algebraize [(f.appTop).hom]
  exact Module.Finite.of_quasiFinite
end S_AlgebraicGeometry_isFinite_of_finite_setOf_exists_section_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isFinite_of_finite_setOf_exists_section_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f]
    (hfin : {x : X | ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint k) = x}.Finite) :
    IsFinite f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isFinite_of_finite_setOf_exists_section_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isFinite_of_isProper_of_finite_setOf_comp_eq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace JacobsonOpenClosedPoints

universe u

theorem eq_univ_of_isOpen_of_closedPoints_subset {X : Type u} [TopologicalSpace X] [JacobsonSpace X]
    {W : Set X} (hW : IsOpen W) (h : closedPoints X ⊆ W) : W = Set.univ := by
  by_contra hne
  have hZ : (Wᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    exact hne
  obtain ⟨z, hz1, hz2⟩ := nonempty_inter_closedPoints hZ hW.isClosed_compl.isLocallyClosed
  exact hz1 (h hz2)

end JacobsonOpenClosedPoints

open JacobsonOpenClosedPoints

theorem solution
    {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{0}} (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType πX] [IsSeparated πX] [IsProper πY]
    (π : Y ⟶ X) (hπ : π ≫ πX = πY)
    (exists_place_above₆ : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) πX,
      {y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) πY | y.1 ≫ π = x.1}.Finite) :
    IsFinite π := by
  classical

  haveI : IsProper (π ≫ πX) := by rw [hπ]; infer_instance
  haveI : IsProper π := IsProper.of_comp π πX
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace πX

  have hfin : ∀ x : X, IsClosed ({x} : Set X) → (π ⁻¹' {x}).Finite := by
    intro x hx

    let xb : Spec (CommRingCat.of k) ⟶ X := pointOfClosedPoint πX x hx
    have hxb : xb ≫ πX = 𝟙 _ := pointOfClosedPoint_comp πX x hx

    let g := pullback.snd π xb

    let Sec := {s : Spec (CommRingCat.of k) ⟶ pullback π xb // s ≫ g = 𝟙 _}
    let T := {y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) πY | y.1 ≫ π = xb}
    have hT : T.Finite := exists_place_above₆ ⟨xb, hxb⟩
    haveI : Finite T := hT.to_subtype
    let ι : Sec → T := fun s =>
      ⟨⟨s.1 ≫ pullback.fst π xb, by
          rw [← hπ, Category.assoc, ← Category.assoc (pullback.fst π xb), pullback.condition,
            Category.assoc, hxb, ← Category.assoc, s.2, Category.id_comp]⟩, by
          show (s.1 ≫ pullback.fst π xb) ≫ π = xb
          rw [Category.assoc, pullback.condition, ← Category.assoc, s.2, Category.id_comp]⟩
    have hι : Function.Injective ι := by
      intro s₁ s₂ h
      apply Subtype.ext
      apply pullback.hom_ext
      · have := congrArg (fun t : T => t.1.1) h
        simpa [ι] using this
      · rw [s₁.2, s₂.2]
    haveI : Finite Sec := Finite.of_injective ι hι

    have hpts : {p : ↥(pullback π xb) | ∃ s : Spec (CommRingCat.of k) ⟶ pullback π xb,
        s ≫ g = 𝟙 _ ∧ s (IsLocalRing.closedPoint k) = p}.Finite := by
      refine (Set.finite_range (fun s : Sec => s.1 (IsLocalRing.closedPoint k))).subset ?_
      rintro p ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    haveI : IsFinite g :=
      AlgebraicGeometry.isFinite_of_finite_setOf_exists_section_of_isAlgClosed g hpts

    have huniv : (Set.univ : Set ↥(pullback π xb)).Finite := by
      rw [← Set.preimage_univ (f := g)]
      exact Set.finite_univ.preimage' fun b _ => g.finite_preimage_singleton b
    haveI : Finite ↥(pullback π xb) := Set.finite_univ_iff.mp huniv

    have hrange : π ⁻¹' {x} = Set.range (pullback.fst π xb) := by
      rw [Scheme.Pullback.range_fst]
      congr 1
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_range]
      constructor
      · intro hz; rw [hz]; exact ⟨IsLocalRing.closedPoint k, pointOfClosedPoint_apply πX x hx _⟩
      · rintro ⟨a, rfl⟩; exact pointOfClosedPoint_apply πX x hx a
    rw [hrange]
    exact Set.finite_range _

  have hV : ∀ x : closedPoints X, ∃ V : X.Opens, x.1 ∈ V ∧ IsFinite (π ∣_ V) :=
    fun x => exists_isFinite_morphismRestrict_of_finite_preimage_singleton π x.1 (hfin x.1 x.2)
  choose V hVmem hVfin using hV

  have hcov : iSup V = ⊤ := by
    apply le_antisymm le_top
    intro z _
    have hW : ((iSup V : X.Opens) : Set X) = Set.univ := by
      apply eq_univ_of_isOpen_of_closedPoints_subset (iSup V).isOpen
      intro x hx
      rw [TopologicalSpace.Opens.coe_iSup]
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hVmem ⟨x, hx⟩⟩
    show z ∈ ((iSup V : X.Opens) : Set X)
    rw [hW]; trivial

  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) V hcov hVfin
end S_AlgebraicGeometry_isFinite_of_isProper_of_finite_setOf_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra

theorem AlgebraicGeometry.isFinite_of_isProper_of_finite_setOf_comp_eq
    {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{0}} (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType πX] [IsSeparated πX] [IsProper πY]
    (π : Y ⟶ X) (hπ : π ≫ πX = πY)
    (exists_place_above₆ : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) πX,
      {y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) πY | y.1 ≫ π = x.1}.Finite) :
    IsFinite π := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isFinite_of_isProper_of_finite_setOf_comp_eq.solution
end
