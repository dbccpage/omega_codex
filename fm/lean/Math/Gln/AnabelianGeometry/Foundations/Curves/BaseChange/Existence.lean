import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Compositum

noncomputable section
open scoped Classical
open IntermediateField Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Compositum₂

theorem curveBaseChange_existence_holds : ExistsConstantCompositum := by
  intro k L _ _ _ _ hL κ _ _ _
  obtain ⟨⟨S, hS⟩, ⟨x, hx, halg⟩, hkcl⟩ := hL
  let T : Set (RatFuncAlgClosure₂ κ) := sig κ x hx halg '' (S : Set L)
  let E := Fld κ x hx halg S
  letI : Algebra L E := (embeddingToCompositum₃ κ x hx halg S hS).toAlgebra
  have hLE : ∀ l : L, ((algebraMap L E l : E) : RatFuncAlgClosure₂ κ) = sig κ x hx halg l := fun _ => rfl
  have hpre : ∀ z : E, (z : RatFuncAlgClosure₂ κ) ∈ T → z ∈ Set.range (algebraMap L E) := by
    rintro z ⟨s, -, hs⟩
    exact ⟨s, Subtype.ext (by rw [hLE, hs])⟩
  have hcl0 : Subfield.closure (Set.range (algebraMap κ E) ∪ Subtype.val ⁻¹' T) = ⊤ := adj_pre_top (κ := κ) T
  let y : E := algebraMap L E x
  have hy0 : ((y : E) : RatFuncAlgClosure₂ κ) = VariableInAlgClosure κ := by rw [hLE]; exact sig_x x hx halg
  have hy : Transcendental κ y := by
    have h := transcendental_Xo κ
    rw [← hy0] at h
    exact (transcendental_algebraMap_iff (algebraMap E (RatFuncAlgClosure₂ κ)).injective).1 h
  refine ⟨E, inferInstance, inferInstance, inferInstance, ⟨⟨S, hS⟩, ⟨x, hx, halg⟩, ?_⟩, ⟨?_, ⟨y, hy, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact hkcl
  · rw [IntermediateField.fg_def]
    refine ⟨Subtype.val ⁻¹' T, (S.finite_toSet.image _).preimage Subtype.val_injective.injOn, ?_⟩
    rw [eq_top_iff]
    intro z _
    show z ∈ Subfield.closure (Set.range (algebraMap κ E) ∪ Subtype.val ⁻¹' T)
    rw [hcl0]
    trivial
  · let φ := RatFunc.algEquivOfTranscendental y hy
    have key : ∀ r : RatFunc κ, algebraMap (RatFunc κ) (RatFuncAlgClosure₂ κ) r =
        algebraMap E (RatFuncAlgClosure₂ κ) (algebraMap κ⟮y⟯ E (φ r)) := by
      let P1 := IsScalarTower.toAlgHom κ (RatFunc κ) (RatFuncAlgClosure₂ κ)
      let P2 := (IsScalarTower.toAlgHom κ E (RatFuncAlgClosure₂ κ)).comp ((IsScalarTower.toAlgHom κ κ⟮y⟯ E).comp φ.toAlgHom)
      have polarization_condition : P1.comp (IsScalarTower.toAlgHom κ κ[X] (RatFunc κ)) =
          P2.comp (IsScalarTower.toAlgHom κ κ[X] (RatFunc κ)) := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', RatFunc.algebraMap_X, P1, P2]
        have hX : ((φ RatFunc.X : κ⟮y⟯) : E) = y := RatFunc.algEquivOfTranscendental_X y hy
        show algebraMap (RatFunc κ) (RatFuncAlgClosure₂ κ) RatFunc.X = (((φ RatFunc.X : κ⟮y⟯) : E) : RatFuncAlgClosure₂ κ)
        rw [hX, hy0]
        rfl
      have hring : P1.toRingHom = P2.toRingHom := IsLocalization.ringHom_ext (nonZeroDivisors κ[X])
        (RingHom.ext fun p => congrArg (fun f => f p) polarization_condition)
      intro r
      exact congrArg (fun f => f r) hring
    constructor
    intro z
    have hcomp : (algebraMap (RatFunc κ) (RatFuncAlgClosure₂ κ)).comp (φ.symm : κ⟮y⟯ ≃+* RatFunc κ) =
        (algebraMap E (RatFuncAlgClosure₂ κ)).comp (algebraMap κ⟮y⟯ E) := by
      ext w
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [key]
      simp
    exact (isAlgebraic_ringHom_iff_of_comp_eq (φ.symm : κ⟮y⟯ ≃+* RatFunc κ) (algebraMap E (RatFuncAlgClosure₂ κ))
      (algebraMap E (RatFuncAlgClosure₂ κ)).injective hcomp).1 (Algebra.IsAlgebraic.isAlgebraic _)
  · intro a ha
    exact minpoly.mem_range_of_degree_eq_one κ a
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible ha.isIntegral))
  · intro a
    apply Subtype.ext
    rw [hLE]
    exact sig_k x hx halg a
  · rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap κ E) ∪ Subtype.val ⁻¹' T) := by
      rw [hcl0]; trivial
    refine Subfield.closure_mono ?_ hz
    rintro w (hw | hw)
    · exact Or.inr hw
    · exact Or.inl (hpre w hw)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
