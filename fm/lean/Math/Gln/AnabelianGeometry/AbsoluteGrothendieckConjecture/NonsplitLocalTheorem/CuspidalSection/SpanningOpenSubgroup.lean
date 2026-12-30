import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.InertiaAction

namespace AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def weightZeroOneEigenHomsOver (π : E →* Γ) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) (U : Subgroup π.ker)
    (H : Subgroup (padicInertiaSubgroup p)) : Set (ContinuousPadicComplexHoms p U) :=
  {ψ | ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ isCyclotomicEigenHom p ρ U H k (ψ : U → ℂ_[p])}

theorem exists_open_span_weightZeroOneEigenHomsOver [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hP : ProP p π.ker) (hFr : IsFreeProP p (⊤ : Subgroup π.ker)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker)
    (hO : isInertiaSectionConjugation p π G3 ρ) (hWE : KernelHomologyHodgeTateZeroOne p π) (U : Subgroup π.ker) (hU : IsOpen (U : Set π.ker)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ InertiaOfOpenSubgroup p G3 ∧ actionPreservesSubgroup p ρ H U ∧
      Submodule.span ℂ_[p] (weightZeroOneEigenHomsOver p π G3 ρ U H) = ⊤ := by
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have := AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.finiteDimensional_hc_of_freeP p hP hFr U hU
  obtain ⟨H1, hH1o, hH1, hK1⟩ := VertexGaloisAction.keeps_open p ρ (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hG3) (inertiaSection_action p π G3 ρ hO) U hU
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  let B := Module.finBasis ℂ_[p] (ContinuousPadicComplexHoms p U)
  choose n c g hg using fun j => Submodule.mem_span_set'.1 (hWE U hU _ (B j).2)
  choose k W hk hWo hW using fun q : (Σ j, Fin (n j)) => (g q.1 q.2).2.2
  let H : Subgroup (padicInertiaSubgroup p) := H1 ⊓ ⨅ q : (Σ j, Fin (n j)), ((W q).comap s).map (InertiaOfOpenSubgroup p G3).subtype
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    refine hH1o.inter (isOpen_iInter_of_finite fun q => ?_)
    rw [Subgroup.coe_map, Subgroup.coe_comap]
    exact (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hG3).isOpenMap_subtype_val _ ((hWo q).preimage hsc)
  have hHW : ∀ q : (Σ j, Fin (n j)), ∀ σ : InertiaOfOpenSubgroup p G3, (σ : padicInertiaSubgroup p) ∈ H → s σ ∈ W q := by
    intro q σ hσ
    obtain ⟨y, hy, hyσ⟩ := Subgroup.mem_map.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hσ).2 q)
    have : y = σ := Subtype.ext hyσ
    rw [← this]
    exact hy
  have hmem : ∀ q : (Σ j, Fin (n j)),
      (⟨(g q.1 q.2 : U → ℂ_[p]), (g q.1 q.2).2.1⟩ : ContinuousPadicComplexHoms p U) ∈ weightZeroOneEigenHomsOver p π G3 ρ U H :=
    fun q => ⟨k q, hk q, inertiaSection_eigenvector p π G3 ρ s hs hρ U _ (g q.1 q.2).2.1 (k q) (W q) (hW q) H (hHW q)⟩
  have hBj : ∀ j, B j ∈ Submodule.span ℂ_[p] (weightZeroOneEigenHomsOver p π G3 ρ U H) := by
    intro j
    have e : B j = ∑ i, c j i • (⟨(g j i : U → ℂ_[p]), (g j i).2.1⟩ : ContinuousPadicComplexHoms p U) := by
      apply Subtype.ext
      funext u
      rw [FreeSenOperatorExistence.th_coe_sum, ← hg j, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem ⟨j, i⟩))
  refine ⟨H, hHo, inf_le_left.trans hH1, fun σ hσ u => hK1 σ (Subgroup.mem_inf.1 hσ).1 u, ?_⟩
  rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact hBj j
end

end
end AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection
