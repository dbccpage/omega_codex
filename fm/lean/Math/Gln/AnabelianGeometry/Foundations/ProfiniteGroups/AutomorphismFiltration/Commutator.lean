import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Part02
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.GradedCommutation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.CommutatorLevelOne
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Kernel

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField AutFiltrationCentrality PowerAutCommutator

theorem commutatorClass_of_discrepancyMemNextLevel (hKe : AuxiliaryKernelStatement) : AuxiliaryClassStatement := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch H _ _ _ _ r r' LD h0 q0 J ctx j hj hP h
  have ctx' := ctx
  obtain ⟨hne, hD, hr, hr', hLD, h0m, _hJ, _hden⟩ := ctx'
  have hD' := hD
  obtain ⟨hsep, _, hG, hCe, _, hA2, _, hord⟩ := hD'
  have hAb : AbelianizationIndependence x := (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hA2 hne hsep).1 hord
  obtain ⟨hq0, -, hbr, hgx⟩ := hLD _ h0m
  have hq0' : 2 ≤ q0 := hq0
  have hrr : ∀ y, r' h0 y = r h0 y := fun y => by simpa using hbr y
  choose g hg using hgx
  have hg' : ∀ i, r' h0 (x i) = g i * x i ^ q0 * (g i)⁻¹ := hg
  have hbe : ∀ i, r h0 (x i) = g i * x i ^ q0 * (g i)⁻¹ := fun i => by rw [← hrr]; exact hg' i
  obtain ⟨c, hc⟩ : ∃ c, c = h0 * h * h0⁻¹ * h⁻¹ := ⟨_, rfl⟩
  have hrc : ExistsConjugatorAtDepth x i0 1 (r' c) := by
    rw [hc]
    exact commutator_mem_autFiltration_one hG hA2 hAb hne r' hr'.1 hr'.2.1 hr'.2.2.2 h0 q0 (by omega) (fun i => ⟨g i, hg' i⟩) h
  have hzc : ExistsConjugatorAtDepth x i0 (j + 1) (zA r r' c) := hKe l D I x i0 ch H r r' LD h0 q0 J ctx j hj hP c hrc
  have hzh : ExistsConjugatorAtDepth x i0 j (zA r r' h) := hP.1 h
  have hE := autFiltration_commutator_mem_succ hG hj hrc hzh
  have hcomp := (conjugatorClassMultiplicative_holds D I x i0 hG hCe hAb hne).2.2.1 (j + 1) (by omega) _ _ hE hzc
  have hsymm : ∀ a y, (r a).symm y = r a⁻¹ y := by
    intro a y; apply (r a).injective
    rw [ContinuousMulEquiv.apply_symm_apply, ← hr.1, mul_inv_cancel, hr.2.1]
  have hsymm' : ∀ a y, (r' a).symm y = r' a⁻¹ y := by
    intro a y; apply (r' a).injective
    rw [ContinuousMulEquiv.apply_symm_apply, ← hr'.1, mul_inv_cancel, hr'.2.1]
  have e1 : ∀ y, r h0 (r' h (r h⁻¹ (r h0⁻¹ y))) = r' c (r' h (r h⁻¹ (r c⁻¹ y))) := by
    intro y
    calc r h0 (r' h (r h⁻¹ (r h0⁻¹ y))) = r' h0 (r' h (r h⁻¹ (r h0⁻¹ y))) := (hrr _).symm
      _ = r' (h0 * h) (r (h⁻¹ * h0⁻¹) y) := by rw [hr'.1, hr.1]
      _ = r' (c * h * h0) (r (h⁻¹ * h0⁻¹) y) := by
        rw [show c * h * h0 = h0 * h by rw [hc]; group]
      _ = r' c (r' h (r' h0 (r (h⁻¹ * h0⁻¹) y))) := by rw [hr'.1, hr'.1]
      _ = r' c (r' h (r h0 (r (h⁻¹ * h0⁻¹) y))) := by rw [hrr]
      _ = r' c (r' h (r h⁻¹ (r c⁻¹ y))) := by
        rw [← hr.1, ← hr.1, show h0 * (h⁻¹ * h0⁻¹) = h⁻¹ * c⁻¹ by rw [hc]; group]
  refine pw l D I x i0 ch hne hD j hj (zA r r' h) (r h0) q0 g hq0' hbe hzh ?_
  have key : ((r h0).symm.trans ((zA r r' h).trans (r h0))).trans (zA r r' h).symm =
      (zA r r' c).trans (((r' c).symm.trans ((zA r r' h).trans (r' c))).trans (zA r r' h).symm) := by
    ext y
    show (zA r r' h).symm _ = (zA r r' h).symm _
    congr 1
    show r h0 (r' h ((r h).symm ((r h0).symm y))) =
      r' c (r' h ((r h).symm ((r' c).symm (r' c ((r c).symm y)))))
    simp only [hsymm, hsymm']
    rw [← hr'.1 c⁻¹ c, inv_mul_cancel, hr'.2.1]
    exact e1 y
  rw [key]; exact hcomp

theorem commutatorClass_holds : AuxiliaryClassStatement := commutatorClass_of_discrepancyMemNextLevel discrepancyMemNextLevel_holds

end AutFiltrationInduction
end G
end PadicSections
