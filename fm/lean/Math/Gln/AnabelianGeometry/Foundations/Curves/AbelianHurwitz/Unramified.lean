import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.Statements
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.ComapValuation
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.DiscretePlaceRestriction

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramified_intermediate_of_unramified_tower (k F F₁ F₂ F₃ : Type) [Field k] [Field F] [Field F₁] [Field F₂]
    [Field F₃] [Algebra k F] [Algebra k F₁] [Algebra k F₂] [Algebra k F₃]
    [Algebra F F₁] [Algebra F F₂] [Algebra F F₃] [Algebra F₁ F₂] [Algebra F₁ F₃] [Algebra F₂ F₃]
    [IsScalarTower k F F₁] [IsScalarTower k F₁ F₂] [IsScalarTower k F₂ F₃]
    [IsScalarTower F F₁ F₂] [IsScalarTower F₁ F₂ F₃] [IsScalarTower F F₁ F₃] [IsScalarTower F F₂ F₃]
    [IsScalarTower k F F₃]
    (hfd : FiniteDimensional F F₃) (hunr : grdOne2GenUnr k F F₃) : grdOne2GenUnr k F₁ F₂ := by
  intro P P' hPP' t ht
  haveI : FiniteDimensional F F₁ :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom F F₁ F₃).toLinearMap
      (IsScalarTower.toAlgHom F F₁ F₃).toRingHom.injective
  haveI : Algebra.IsAlgebraic F F₁ := Algebra.IsAlgebraic.of_finite F F₁
  obtain ⟨W, hW⟩ := exists_valuationSubring_extension₂ (algebraMap F₂ F₃) P'.1
  obtain ⟨hne, s, hs1, hsu⟩ := exists_uniformizer_comap_of_isAlgebraic (K := F) (L := F₁) P.1 P.2.2 t ht.1 ht.2
  have hW1 : W.comap (algebraMap F₁ F₃) = P.1 := by
    rw [← hPP', ← hW]
    ext x
    simp only [ValuationSubring.mem_comap]
    rw [IsScalarTower.algebraMap_apply F₁ F₂ F₃]
  have hW0 : W.comap (algebraMap F F₃) = P.1.comap (algebraMap F F₁) := by
    rw [← hW1]
    ext x
    simp only [ValuationSubring.mem_comap]
    rw [IsScalarTower.algebraMap_apply F F₁ F₃]
  let P₀ : HPlace k F := ⟨P.1.comap (algebraMap F F₁), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply k F F₁]
    exact P.2.1 c, hne⟩
  have hWtop : W ≠ ⊤ := by
    intro h
    apply P'.2.2
    rw [← hW, h]
    ext x
    simp
  let Wp : HPlace k F₃ := ⟨W, fun c => by
    rw [IsScalarTower.algebraMap_apply k F₂ F₃, ← ValuationSubring.mem_comap, hW]
    exact P'.2.1 c, hWtop⟩
  have hSu : IsUnif Wp (algebraMap F F₃ s) := hunr P₀ Wp hW0 s ⟨hs1, hsu⟩
  have hsP : P.1.valuation (algebraMap F F₁ s) < 1 :=
    (valuation_lt_one_iff_of_comap_eq (algebraMap F F₁) P.1 _ rfl s).1 hs1
  have hsW : W.valuation (algebraMap F F₃ s) ≤ W.valuation (algebraMap F₂ F₃ (algebraMap F₁ F₂ t)) := by
    rw [IsScalarTower.algebraMap_apply F F₁ F₃, ← IsScalarTower.algebraMap_apply F₁ F₂ F₃,
      ← valuation_le_iff_of_comap_eq₂ (algebraMap F₁ F₃) W P.1 hW1]
    exact ht.2 _ hsP
  refine ⟨(valuation_lt_one_iff_of_comap_eq (algebraMap F₁ F₂) P'.1 P.1 hPP' t).1 ht.1, ?_⟩
  intro a ha
  rw [valuation_le_iff_of_comap_eq₂ (algebraMap F₂ F₃) W P'.1 hW]
  rw [valuation_lt_one_iff_of_comap_eq (algebraMap F₂ F₃) W P'.1 hW] at ha
  exact (hSu.2 _ ha).trans hsW

theorem unramifiedIntermediateStep_holds : UnramifiedIntermediateStep := by
  intro k F F₁ F₂ F₃
  intros
  exact unramified_intermediate_of_unramified_tower k F F₁ F₂ F₃ ‹_› ‹_›

end G
end PadicSections
