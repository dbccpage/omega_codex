import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.PullbackImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.Main

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {ρ : H0 →* MulAut F} {ρ' : H0 →* MulAut E}
  {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} {π : F →* E}

theorem weights_zero_one_le_mult_capped (hMH : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hg : 1 ≤ g)
    (hGS : GalHypS p H0 E ρ')
    (hπ : Continuous π) (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    (hker : ∀ z : F, π z = 1 ↔ z ∈ (Subgroup.normalClosure (Set.range x)).topologicalClosure)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup E))]
    (Th0 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup E))) (hTh0 : ThSpec p ρ' ⊤ Th0) (k : ℤ) :
    (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) ≤ mult p (⊤ : Subgroup E) Th0 k := by
  classical
  obtain ⟨hfdF, ⟨ThF, hThF⟩, -, -, -⟩ :=
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main p H0 F ρ hMH.1 (⊤ : Subgroup F) inferInstance isOpen_univ
  have hN : ∀ u : F, u ∈ (⊤ : Subgroup F) ↔ π u ∈ (⊤ : Subgroup E) :=
    fun u => iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hle : ∀ j : ℤ, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.cappedWeightMultiplicity p x (⊤ : Subgroup F) ThF j ≤ mult p (⊤ : Subgroup E) Th0 j := by
    intro j
    have hsub : (Module.End.eigenspace ThF (j : ℂ_[p]) ⊓ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.HCb p x ⊤ : Submodule ℂ_[p] _) ≤
        (Module.End.eigenspace Th0 (j : ℂ_[p])).map (continuousHomPullback p π hπ ⊤ ⊤ hN) := by
      rintro ψ ⟨hψe, hψb⟩
      obtain ⟨φ, rfl⟩ := mem_range_continuousHomPullback p (hπ := hπ) (M := ⊤) (N := ⊤) (hN := hN) hs isOpen_univ x hker ψ hψb
      refine ⟨φ, ?_, rfl⟩
      show φ ∈ Module.End.eigenspace Th0 (j : ℂ_[p])
      rw [Module.End.mem_eigenspace_iff]
      apply continuousHomPullback_injective p hs
      rw [iota_Th p (hπ := hπ) (hN := hN) hGS.2.2.2.2.2 he isOpen_univ Th0 ThF hTh0 hThF φ, map_smul]
      exact Module.End.mem_eigenspace_iff.1 hψe
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  obtain ⟨m0, m1, -⟩ := AbsoluteGrothendieck.ClosedSurfaceGroups.cappedGroupWeights_holds p H0 F ρ g n α β x hMH hZ hg ThF hThF
  by_cases k0 : k = 0
  · subst k0; simpa using m0.trans (hle 0)
  · by_cases k1 : k = 1
    · subst k1; simpa using m1.trans (hle 1)
    · simp [k0, k1]

end
end
end AbsoluteGrothendieck.UniformWeights.CapU
