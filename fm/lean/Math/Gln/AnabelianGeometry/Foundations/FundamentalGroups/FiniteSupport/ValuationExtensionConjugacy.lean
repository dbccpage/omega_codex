import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.TowerEmbeddingStatements

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

def ValuationSubringExtends : Prop :=
  ∀ (M L : Type) [Field M] [Field L] (f : M →+* L) (W : ValuationSubring M),
    ∃ w : ValuationSubring L, W = w.comap f

def ValuationSubringsOfClosureConjugate : Prop :=
  ∀ (K : Type) [Field K] (E : IntermediateField K (AlgebraicClosure K))
    (w' w'' : ValuationSubring (AlgebraicClosure K)),
    w'.comap E.val.toRingHom = w''.comap E.val.toRingHom →
    ∃ τ : AlgebraicClosure K ≃+* AlgebraicClosure K,
      (∀ x : E, τ (x : AlgebraicClosure K) = x) ∧ ∀ a, τ a ∈ w' ↔ a ∈ w''

theorem facInDExt_holds : ValuationSubringExtends := by
  intro M L _ _ f W
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp W.subtype)
  refine ⟨A, le_antisymm (fun x hx => hA ⟨x, hx⟩) ?_⟩
  intro x hx
  by_contra hxW
  have hx0 : x ≠ 0 := fun h => hxW (h ▸ W.zero_mem)
  have hi : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
  have hfx : f x ∈ A := hx
  have hu : IsUnit ((f.comp W.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hi⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext ?_⟩
    simp [hx0]
  have hu' := hloc.map_nonunit _ hu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu'
  have : (y : M) = x := by
    have h1 := congrArg Subtype.val hy
    simp at h1
    field_simp at h1
    exact h1
  exact hxW (this ▸ y.2)

theorem facInD_of (hC : ValuationSubringsOfClosureConjugate) : TowerPlaceLiftsToClosure := by
  intro l k' _ _ W
  refine ⟨facInDExt_holds _ _ _ W.1, ?_⟩
  intro w' w'' h' h''
  exact hC _ _ w' w'' (h'.symm.trans h'')

end FiniteSupportSections
end G
end PadicSections
