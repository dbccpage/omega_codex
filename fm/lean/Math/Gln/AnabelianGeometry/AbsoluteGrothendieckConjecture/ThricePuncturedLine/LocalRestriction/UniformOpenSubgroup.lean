import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.EigenHomomorphisms

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (l : ℕ) [Fact l.Prime]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ ℚ} {ι : Kb ℚ →+* Qb l}
  {H0 : Subgroup (padicInertiaSubgroup l)}

theorem hodgeTate_action_of_extension [CompactSpace pr.ker] [T2Space E] [TotallyDisconnectedSpace E] (hP : ProP l pr.ker)
    (hFr : IsFreeProP l (⊤ : Subgroup pr.ker)) (h0 : IsOpen (H0 : Set (padicInertiaSubgroup l))) (ρ : H0 →* MulAut pr.ker)
    (hA : isJointlyContinuousAction l H0 pr.ker ρ) (s : H0 →* Gam pr l ι) (hsc : Continuous s)
    (hs : ∀ σ : H0, (s σ : E × padicAbsGaloisGroup l).2 = ((σ : padicInertiaSubgroup l) : padicAbsGaloisGroup l))
    (hρ : ∀ (σ : H0) (f : pr.ker), ((ρ σ f : pr.ker) : E) = (s σ : E × padicAbsGaloisGroup l).1 * f * (s σ : E × padicAbsGaloisGroup l).1⁻¹)
    (hG : G1E l pr ι) : openSubgroupHomologyHodgeTate l H0 pr.ker ρ := by
  intro U hU
  have := finiteDimensional_continuousHoms_of_isOpen l hP hFr U hU
  obtain ⟨H1, hH1o, hH1, hK1⟩ := VertexGaloisAction.keeps_open l ρ h0 hA U hU
  let B := Module.finBasis ℂ_[l] (ContinuousPadicComplexHoms l U)
  choose n c g hg using fun j => Submodule.mem_span_set'.1 (hG U hU _ (B j).2)
  choose k W hWo hW using fun q : (Σ j, Fin (n j)) => (g q.1 q.2).2.2
  let H : Subgroup (padicInertiaSubgroup l) := H1 ⊓ ⨅ q : (Σ j, Fin (n j)), ((W q).comap s).map H0.subtype
  have hHo : IsOpen (H : Set (padicInertiaSubgroup l)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    refine hH1o.inter (isOpen_iInter_of_finite fun q => ?_)
    rw [Subgroup.coe_map, Subgroup.coe_comap]
    exact h0.isOpenMap_subtype_val _ ((hWo q).preimage hsc)
  have hHW : ∀ q : (Σ j, Fin (n j)), ∀ σ : H0, (σ : padicInertiaSubgroup l) ∈ H → s σ ∈ W q := by
    intro q σ hσ
    obtain ⟨y, hy, hyσ⟩ := Subgroup.mem_map.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hσ).2 q)
    have : y = σ := Subtype.ext hyσ
    rw [← this]
    exact hy
  let S : Set (ContinuousPadicComplexHoms l U) := {ψ | ∃ k : ℤ, isCyclotomicEigenHom l ρ U H k (ψ : U → ℂ_[l])}
  have hmem : ∀ q : (Σ j, Fin (n j)), (⟨(g q.1 q.2 : U → ℂ_[l]), (g q.1 q.2).2.1⟩ : ContinuousPadicComplexHoms l U) ∈ S :=
    fun q => ⟨k q, eigenHom_of_section l ρ s hs hρ U _ (g q.1 q.2).2.1 (k q) (W q) (hW q) H (hHW q)⟩
  have hBj : ∀ j, B j ∈ Submodule.span ℂ_[l] S := by
    intro j
    have e : B j = ∑ i, c j i • (⟨(g j i : U → ℂ_[l]), (g j i).2.1⟩ : ContinuousPadicComplexHoms l U) := by
      apply Subtype.ext
      funext u
      rw [FreeSenOperatorExistence.th_coe_sum, ← hg j, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem ⟨j, i⟩))
  have hsp : Submodule.span ℂ_[l] S = ⊤ := by
    rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hBj j
  refine ⟨H, hHo, inf_le_left.trans hH1, fun σ hσ u => hK1 σ (Subgroup.mem_inf.1 hσ).1 u, fun φ hφ => ?_⟩
  have hm : (⟨φ, hφ⟩ : ContinuousPadicComplexHoms l U) ∈ Submodule.span ℂ_[l] S := hsp ▸ Submodule.mem_top
  obtain ⟨n', c', g', hg'⟩ := Submodule.mem_span_set'.1 hm
  choose k' hk' using fun i => (g' i).2
  refine ⟨n', c', fun i => ((g' i : ContinuousPadicComplexHoms l U) : U → ℂ_[l]), k', hk', ?_⟩
  funext u
  have e := congrFun (congrArg Subtype.val hg') u
  rw [FreeSenOperatorExistence.th_coe_sum] at e
  exact e.symm

end
end AbsoluteGrothendieck.ThricePuncturedLine
