import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
section
namespace FermatProofs.S_AlgebraicGeometry_eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace UnramifiedRigidity

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

theorem isOpen_range_diagonal [FormallyUnramified g] [LocallyOfFiniteType g] :
    IsOpen (Set.range (pullback.diagonal g).base) :=
  (pullback.diagonal g).isOpenEmbedding.isOpen_range

theorem isClosed_range_diagonal [IsSeparated g] :
    IsClosed (Set.range (pullback.diagonal g).base) := by
  haveI : IsClosedImmersion (pullback.diagonal g) := IsSeparated.isClosedImmersion_diagonal
  exact (pullback.diagonal g).isClosedEmbedding.isClosed_range

variable {g}

theorem comp_lift_eq_comp_diagonal {T Z : Scheme.{u}} (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) (hp : p ≫ u₁ = p ≫ u₂) :
    p ≫ pullback.lift u₁ u₂ hg = (p ≫ u₁) ≫ pullback.diagonal g := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst,
      Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd,
      Category.comp_id, hp]

theorem eq_of_comp_eq {T Z : Scheme.{u}} [FormallyUnramified g] [LocallyOfFiniteType g]
    [IsSeparated g] [PreconnectedSpace T]
    (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) [Nonempty Z] (hp : p ≫ u₁ = p ≫ u₂) : u₁ = u₂ := by
  set v : T ⟶ pullback g g := pullback.lift u₁ u₂ hg with hv
  set W : Set T := v.base ⁻¹' Set.range (pullback.diagonal g).base with hW
  have hWclopen : IsClopen W :=
    ⟨(isClosed_range_diagonal g).preimage v.base.hom.continuous,
      (isOpen_range_diagonal g).preimage v.base.hom.continuous⟩
  have hWne : W.Nonempty := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    refine ⟨p.base z, ?_⟩
    show v.base (p.base z) ∈ Set.range (pullback.diagonal g).base
    refine ⟨u₁.base (p.base z), ?_⟩
    have h := comp_lift_eq_comp_diagonal u₁ u₂ hg p hp
    have h' := congrArg (fun φ : Z ⟶ pullback g g => φ.base z) h
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h'
    exact h'.symm
  have hWuniv : W = Set.univ := by
    rcases isClopen_iff.mp hWclopen with h | h
    · exact absurd h hWne.ne_empty
    · exact h
  have hrange : Set.range v.base ⊆ Set.range (pullback.diagonal g).base := by
    rintro _ ⟨t, rfl⟩
    have ht : t ∈ W := by rw [hWuniv]; exact Set.mem_univ t
    exact ht
  set l : T ⟶ X := IsOpenImmersion.lift (pullback.diagonal g) v hrange with hl
  have hlv : l ≫ pullback.diagonal g = v := IsOpenImmersion.lift_fac _ _ hrange
  have h1 : u₁ = l := by
    calc u₁ = v ≫ pullback.fst g g := by rw [hv, pullback.lift_fst]
      _ = (l ≫ pullback.diagonal g) ≫ pullback.fst g g := by rw [hlv]
      _ = l := by simp
  have h2 : u₂ = l := by
    calc u₂ = v ≫ pullback.snd g g := by rw [hv, pullback.lift_snd]
      _ = (l ≫ pullback.diagonal g) ≫ pullback.snd g g := by rw [hlv]
      _ = l := by simp
  rw [h1, h2]

end UnramifiedRigidity

theorem solution
    {X Y T Z : Scheme.{u}} (g : X ⟶ Y) [FormallyUnramified g] [LocallyOfFiniteType g]
    [IsSeparated g] [PreconnectedSpace T]
    (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) [Nonempty Z] (hp : p ≫ u₁ = p ≫ u₂) :
    u₁ = u₂ :=
  UnramifiedRigidity.eq_of_comp_eq u₁ u₂ hg p hp
end S_AlgebraicGeometry_eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace
    {X Y T Z : Scheme.{u}} (g : X ⟶ Y) [FormallyUnramified g] [LocallyOfFiniteType g]
    [IsSeparated g] [PreconnectedSpace T]
    (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) [Nonempty Z] (hp : p ≫ u₁ = p ≫ u₂) :
    u₁ = u₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_isTorsionPoint_of_comp_eq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace TorsionPointRigidity

theorem preconnectedSpace_of_forall_specializes {α : Type*} [TopologicalSpace α] (c : α)
    (hc : ∀ x : α, x ⤳ c) : PreconnectedSpace α := by
  refine ⟨fun U V hU hV hUV hxU' hyV' => ?_⟩
  obtain ⟨x, -, hxU⟩ := hxU'
  obtain ⟨y, -, hyV⟩ := hyV'
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hxV : x ∉ V := fun hxV => by
    have : x ∈ Set.univ ∩ (U ∩ V) := ⟨Set.mem_univ x, hxU, hxV⟩
    rw [h] at this; exact this
  have hyU : y ∉ U := fun hyU => by
    have : y ∈ Set.univ ∩ (U ∩ V) := ⟨Set.mem_univ y, hyU, hyV⟩
    rw [h] at this; exact this
  have hcV : c ∈ Vᶜ := (hc x).mem_closed hV.isClosed_compl hxV
  have hcU : c ∈ Uᶜ := (hc y).mem_closed hU.isClosed_compl hyU
  rcases hUV (Set.mem_univ c) with hcU' | hcV'
  · exact hcU hcU'
  · exact hcV hcV'

scoped instance preconnectedSpace_spec_of_isLocalRing (O : Type u) [CommRing O] [IsLocalRing O] :
    PreconnectedSpace (Spec (CommRingCat.of O)) :=
  preconnectedSpace_of_forall_specializes (IsLocalRing.closedPoint O)
    (fun x => IsLocalRing.specializes_closedPoint x)

scoped instance connectedSpace_spec_of_isLocalRing (O : Type u) [CommRing O] [IsLocalRing O] :
    ConnectedSpace (Spec (CommRingCat.of O)) where
  toNonempty := ⟨IsLocalRing.closedPoint O⟩

section Torsion

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem coe_nsmul_eq_comp_schemeNsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    (G.nsmul t n x).1 = x.1 ≫ G.schemeNsmul n := by
  have hx : schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
    Subtype.ext (Category.comp_id x.1)
  have h := G.nsmul_natural f t x.1 x.2 n RelativeGroupLaw.idPoint
  rw [hx] at h
  rw [← h]
  rfl

theorem coe_comp_schemeNsmul_of_isTorsionPoint (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) {x : SchemeHomOver t f}
    (hx : G.IsTorsionPoint t n x) :
    x.1 ≫ G.schemeNsmul n = (G.one t).1 := by
  rw [← coe_nsmul_eq_comp_schemeNsmul, hx]

variable [IsLocalRing R]

theorem eq_of_isTorsionPoint_of_comp_eq [IsSeparated f] [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R))
    {T : Scheme.{u}} [PreconnectedSpace T] (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) (hx : G.IsTorsionPoint t n x) (hy : G.IsTorsionPoint t n y)
    {Z : Scheme.{u}} [Nonempty Z] (p : Z ⟶ T) (hp : p ≫ x.1 = p ≫ y.1) :
    x = y := by
  haveI : FormallyUnramified (G.schemeNsmul n) :=
    GoodReductionJacobian.RelativeGroupLaw.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
      G hcomm n hn
  haveI : LocallyOfFiniteType (G.schemeNsmul n ≫ f) := by
    rw [G.schemeNsmul_over n]; infer_instance
  haveI : LocallyOfFiniteType (G.schemeNsmul n) := locallyOfFiniteType_of_comp _ f
  haveI : IsSeparated (G.schemeNsmul n ≫ f) := by
    rw [G.schemeNsmul_over n]; infer_instance
  haveI : IsSeparated (G.schemeNsmul n) := IsSeparated.of_comp _ f
  apply Subtype.ext
  refine AlgebraicGeometry.eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace
    (G.schemeNsmul n) x.1 y.1 ?_ p hp
  rw [coe_comp_schemeNsmul_of_isTorsionPoint G t n hx,
    coe_comp_schemeNsmul_of_isTorsionPoint G t n hy]

theorem eq_of_isTorsionPoint_of_residue_comp_eq [IsSeparated f] [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R))
    (O : Type u) [CommRing O] [IsLocalRing O]
    (t : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) (hx : G.IsTorsionPoint t n x) (hy : G.IsTorsionPoint t n y)
    (hres : Spec.map (CommRingCat.ofHom (IsLocalRing.residue O)) ≫ x.1 =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue O)) ≫ y.1) :
    x = y :=
  eq_of_isTorsionPoint_of_comp_eq G hcomm n hn t x y hx hy
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) hres

end Torsion

end TorsionPointRigidity
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_isTorsionPoint_of_comp_eq.TorsionPointRigidity"

theorem solution
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} [IsSeparated f] [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R))
    {T : Scheme.{u}} [PreconnectedSpace T] (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) (hx : G.IsTorsionPoint t n x) (hy : G.IsTorsionPoint t n y)
    {Z : Scheme.{u}} [Nonempty Z] (p : Z ⟶ T) (hp : p ≫ x.1 = p ≫ y.1) :
    x = y :=
  TorsionPointRigidity.eq_of_isTorsionPoint_of_comp_eq G hcomm n hn t x y hx hy p hp
end S_GoodReductionJacobian_RelativeGroupLaw_eq_of_isTorsionPoint_of_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.eq_of_isTorsionPoint_of_comp_eq
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} [IsSeparated f] [LocallyOfFiniteType f]
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R))
    {T : Scheme.{u}} [PreconnectedSpace T] (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) (hx : G.IsTorsionPoint t n x) (hy : G.IsTorsionPoint t n y)
    {Z : Scheme.{u}} [Nonempty Z] (p : Z ⟶ T) (hp : p ≫ x.1 = p ≫ y.1) :
    x = y := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_isTorsionPoint_of_comp_eq.solution
end
