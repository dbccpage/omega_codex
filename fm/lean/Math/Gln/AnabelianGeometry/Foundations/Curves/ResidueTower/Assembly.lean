import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Exhaustion

noncomputable section

namespace PadicSections
namespace G

open B

private theorem isGenus_unique₃ {K F : Type} [Field K] [Field F] [Algebra K F] {g g' : ℤ}
    (h : IsGenus K F g) (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h.1 D').2
  have b := (h'.1 D).2
  omega

theorem residueTowerFields_of_funField_of_places (hFun : ResidueCurveFunctionFieldGenus) (hAlg : ResidueClosureAlgebraic)
    (hLay : LayerResidueGaloisPrimePowerDegree) (hPl : LayerResidueUnramifiedOffPlaces) : ResidueFieldLeReducedTower := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  obtain ⟨hF, hGn⟩ := hFun hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS
  have hA := hAlg hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS
  obtain ⟨Sb, hinj, hun⟩ := hPl hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS
  refine ⟨Sb, ⟨hF, hGn, hinj, ⟨Set.finite_range Sb, fun g' hg' => ?_⟩, inferInstance, hA⟩, fun a => ?_⟩
  · have e := isGenus_unique₃ hGn hg'
    have h0 := hC.2.2.2.1.2 (g : ℤ) hC.2.1
    rw [Set.ncard_range_of_injective hC.2.2.1] at h0
    rw [Set.ncard_range_of_injective hinj, ← e]
    exact h0
  · obtain ⟨N, hN, haN⟩ := towerExhaustedByFiniteLayers_holds k₁ L A l (Set.range S) (a : twT k₁ L A l (Set.range S))
    obtain ⟨hfd, hgal, m, hm⟩ := hLay hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS N hN
    have hmem : grdOneRed W a ∈ layerResidueField W N :=
      IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩
    have hle : layerResidueField W N ≤ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) := by
      delta twT
      exact @le_iSup_of_le (IntermediateField (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) {E : IntermediateField (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) // FiniteDimensional (IsLocalRing.ResidueField (towerRingComapBase W)) E ∧ IsGalois (IsLocalRing.ResidueField (towerRingComapBase W)) E ∧
          (∃ a : ℕ, Module.finrank (IsLocalRing.ResidueField (towerRingComapBase W)) E = l ^ a) ∧ twUnramOff (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) (Set.range Sb) E}
        IntermediateField.instCompleteLattice (fun E => E.1) (layerResidueField W N)
        ⟨layerResidueField W N, hfd, hgal, ⟨m, hm⟩, hun N hN⟩
        (@le_refl _ IntermediateField.instCompleteLattice.toPartialOrder.toPreorder _)
    exact hle hmem

end G
end PadicSections
