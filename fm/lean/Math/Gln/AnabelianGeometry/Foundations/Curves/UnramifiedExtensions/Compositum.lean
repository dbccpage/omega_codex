import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.InertiaRestriction

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem eq_one_of_mem_galoisInertiaSet_iSup [Algebra.IsAlgebraic L A] (S : Set (HPlace k L)) {ι : Type}
    (Ei : ι → IntermediateField L A) (F : IntermediateField L A) (hF : F = ⨆ i, Ei i)
    (hn : ∀ i, Normal L (Ei i)) (hu : ∀ i, twUnramOff k L A S (Ei i)) (σ : F ≃ₐ[L] F)
    (W : ValuationSubring F) (hW : W ≠ ⊤) (hk : ∀ c : k, algebraMap L F (algebraMap k L c) ∈ W)
    (hS : ¬ twOverSet k L S F W) (hσ : σ ∈ galoisInertiaSet L F W) : σ = 1 := by
  have hle : ∀ i, Ei i ≤ F := fun i => hF ▸ le_iSup Ei i
  have fix : ∀ i, ∀ x (hx : x ∈ Ei i), σ ⟨x, hle i hx⟩ = ⟨x, hle i hx⟩ := by
    intro i x hx
    haveI := hn i
    set Wi := W.comap (IntermediateField.inclusion (hle i) : Ei i →+* F) with hWi_def
    have h1 : restrictToNormalSubfield (hle i) σ ∈ galoisInertiaSet L (Ei i) Wi := restrictToNormalSubfield_mem_galoisInertiaSet (hle i) σ W hσ
    have hWi : Wi ≠ ⊤ := by
      letI : Algebra (Ei i) F := (IntermediateField.inclusion (hle i)).toAlgebra
      haveI : IsScalarTower L (Ei i) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : Algebra.IsAlgebraic (Ei i) F := Algebra.IsAlgebraic.tower_top (K := L) (Ei i)
      exact LNormA_comap_ne_top (F' := Ei i) W hW
    have hki : ∀ c : k, algebraMap L (Ei i) (algebraMap k L c) ∈ Wi := fun c => hk c
    have hSi : ¬ twOverSet k L S (Ei i) Wi := by
      rintro ⟨V, hV, hVe⟩
      exact hS ⟨V, hV, hVe⟩
    have h2 := hu i Wi hWi hki hSi
    rw [h2, Set.mem_singleton_iff] at h1
    have h3 := restrictToNormalSubfield_apply (hle i) σ ⟨x, hx⟩
    rw [h1, AlgEquiv.one_apply] at h3
    exact h3.symm
  have hadj : F = IntermediateField.adjoin L (⋃ i, (Ei i : Set A)) :=
    hF.trans (IntermediateField.iSup_eq_adjoin (F := L) (E := A) (f := Ei))
  have key : σ.toAlgHom = AlgHom.id L F := by
    refine IntermediateField.algHom_ext_of_eq_adjoin (F := L) (S := F) (hS := hadj) fun x hx => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact fix i x hi
  ext y
  exact congrArg Subtype.val (DFunLike.congr_fun key y)

end G
end PadicSections
