import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GaloisClosureFinite

open HE KummerReductionSourceData Polynomial

theorem le_galoisClosureOverAdjoin {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) : K2 ≤ galoisClosureOverAdjoin K2 k y := by
  intro x hx
  apply IntermediateField.subset_adjoin
  refine ⟨⟨x, hx⟩, ?_⟩
  have h1 : (K2.val.toRingHom) (eval₂ (algebraMap (IntermediateField.adjoin k {y}) K2)
      (⟨x, hx⟩ : K2) (minpoly (IntermediateField.adjoin k {y}) (⟨x, hx⟩ : K2))) = 0 := by
    rw [← aeval_def, minpoly.aeval, map_zero]
  rw [hom_eval₂] at h1
  show eval x (map (adjoinToClosure K2 k y) _) = 0
  rw [eval_map]
  exact h1

theorem finiteDimensional_galoisClosureOverAdjoin {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K'))
    (k : Type) [Field k] [Algebra k K2] (y : K2) [FiniteDimensional K' K2]
    (hfg : (⊤ : IntermediateField k K2).FG)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k {y}) K2) :
    FiniteDimensional K' (galoisClosureOverAdjoin K2 k y) := by
  set F := IntermediateField.adjoin k {y} with hF
  letI : Algebra F (Cl K') := (adjoinToClosure K2 k y).toAlgebra
  haveI : IsScalarTower F K2 (Cl K') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := hsep
  haveI : Algebra.EssFiniteType k K2 := IntermediateField.fg_top_iff.mp hfg
  haveI : Algebra.EssFiniteType F K2 := Algebra.EssFiniteType.of_comp k F K2
  obtain ⟨t0, ht0⟩ := IntermediateField.fg_top F K2
  haveI : FiniteDimensional F K2 := by
    have h2 : FiniteDimensional F (IntermediateField.adjoin F (t0 : Set K2)) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsSeparable.isIntegral F x)
    rw [ht0] at h2
    exact (IntermediateField.topEquiv (F := F) (E := K2)).toLinearEquiv.finiteDimensional
  set N := IntermediateField.normalClosure F K2 (Cl K') with hN
  have hNfg : N.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨t, ht⟩ := hNfg
  have hS : ∀ z ∈ minpolyRootsSet K2 k y, z ∈ N := by
    rintro z ⟨x, hx⟩
    have hz : aeval z (minpoly F x) = 0 := by
      rw [aeval_def, ← eval_map]; exact hx
    obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun s => ⟨Algebra.IsSeparable.isIntegral F s, IsAlgClosed.splits _⟩) hz
    exact σ.fieldRange_le_normalClosure ⟨x, hσ⟩
  set M : IntermediateField K' (Cl K') := K2 ⊔ IntermediateField.adjoin K' (t : Set (Cl K'))
    with hM
  have hNM : ∀ z ∈ N, z ∈ M := by
    intro z hz
    rw [← ht] at hz
    have hle : IntermediateField.adjoin F (t : Set (Cl K')) ≤
        M.toSubfield.toIntermediateField (K := F) (fun c =>
          show ((algebraMap F K2 c : K2) : Cl K') ∈ M from
            (le_sup_left : K2 ≤ M) (algebraMap F K2 c).2) :=
      IntermediateField.adjoin_le_iff.mpr (fun w hw =>
        (le_sup_right : _ ≤ M) (IntermediateField.subset_adjoin K' _ hw))
    exact hle hz
  have hL0M : galoisClosureOverAdjoin K2 k y ≤ M :=
    IntermediateField.adjoin_le_iff.mpr (fun z hz => hNM z (hS z hz))
  haveI : FiniteDimensional K' (IntermediateField.adjoin K' (t : Set (Cl K'))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : FiniteDimensional K' M := IntermediateField.finiteDimensional_sup _ _
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hL0M).toLinearMap
    (IntermediateField.inclusion hL0M).injective

end GaloisClosureFinite
end G
end PadicSections
