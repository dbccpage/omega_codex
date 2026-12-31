import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.Part07

noncomputable section

namespace PadicSections
namespace G
namespace PlaceFiberFinite

open B GeometricTowerFields GeometricPlaceAction PlaceRestrictionFrobenius PlaceBelowConstantExt

set_option linter.unusedSectionVars false

variable {p : ℕ} {K : Type} [Field K] (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']
  (h1 : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)

include h1 in
theorem fib_fin (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : B.IsFunField ka K) {Γ : Type} [Group Γ] [Fintype Γ] {lift : Γ → HE.GK K}
    (hD : Dat (p := p) L' Γ lift) (U : Subgroup (HE.GK K)) (hU : ∀ u ∈ U, ∀ a ∈ L', u a = a)
    (hls : ∀ σ ∈ HE.barPart p ⊤, ∃ γ, (lift γ)⁻¹ * σ ∈ U) (v : B.HPlace ka K) :
    {x : HPlace (kk p K) L' | x.1.comap (algebraMap K L') = v.1}.Finite := by
  classical
  let _ := geometricPlaceAction₂ L' h1 hD
  have hLL := GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1
  set Yv : Set (ValuationSubring (LL p K)) :=
    Subtype.val '' {y : HPlace (kk p K) (LL p K) | piK p K y = v.1} with hYvd
  obtain ⟨-, exists_place_above₆⟩ := PlaceFiberCount.placeFibreCardEqDegree_holds p hp ka K hK
  obtain ⟨hfin, -, -⟩ := exists_place_above₆ v.1 v.2.2
  have hYv : Yv.Finite := hfin.image _
  have hmemY : ∀ x : HPlace (kk p K) L', prj L' hLL x ∈ Yv ↔ x.1.comap (algebraMap K L') = v.1 := by
    intro x; constructor
    · rintro ⟨y, hy, hyx⟩
      have : yP L' h1 x = y := Subtype.ext (by rw [yP_val_eq_prj]; exact hyx.symm)
      rw [← piK_yP_eq_comap L' h1, this]; exact hy
    · intro hx
      exact ⟨yP L' h1 x, by show piK p K (yP L' h1 x) = v.1; rw [piK_yP_eq_comap]; exact hx, rfl⟩
  have htr : ∀ x x' : HPlace (kk p K) L', prj L' hLL x ∈ Yv → prj L' hLL x = prj L' hLL x' →
      ∃ g : Γ, g • x = x' := by
    intro x x' _ he
    obtain ⟨γ, hγ⟩ := FunctionFieldLFunctionRoots.liftsTransitiveOnValuationRings_holds p K L' hLL Γ lift U hU hls x.1 x'.1 he
    refine ⟨γ, Subtype.ext ?_⟩
    ext b
    show b ∈ (pl L' h1 hD γ x).1 ↔ b ∈ x'.1
    rw [mem_place_restrictedAut_aux]
    refine hγ _ _ ?_
    rw [coe_restrictAut_apply, ← hD.2.1 _ _ _ b.2, mul_inv_cancel, hD.2.2.1 _ b.2]
  have := FiberStabilizerCount.finite_preimage_of_transitive_on_fibers (prj L' hLL) (fun g x => proj_place_frobenius_aux L' h1 hD hLL g x) Yv hYv htr
  refine this.subset fun x hx => ?_
  exact (hmemY x).2 hx

end PlaceFiberFinite
end G
end PadicSections
