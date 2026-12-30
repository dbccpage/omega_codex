import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.Pullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Dimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.Basic

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mem_range_continuousHomPullback {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [Group E] [TopologicalSpace E] [T2Space E] {π : F →* E} {hπ : Continuous π}
    (hs : Function.Surjective π) {M : Subgroup E} {N : Subgroup F}
    {hN : ∀ u : F, u ∈ N ↔ π u ∈ M} (hM : IsOpen (M : Set E)) {n : ℕ} (x : Fin n → F)
    (hker : ∀ z : F, π z = 1 ↔ z ∈ (Subgroup.normalClosure (Set.range x)).topologicalClosure)
    (ψ : ContinuousPadicComplexHoms p N) (hψ : ψ ∈ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.HCb p x N) : ∃ φ, continuousHomPullback p π hπ M N hN φ = ψ := by
  obtain rfl : N = M.comap π := Subgroup.ext hN
  have hNo : IsOpen ((M.comap π : Subgroup F) : Set F) := hM.preimage hπ
  have hNc : IsClosed ((M.comap π : Subgroup F) : Set F) := Subgroup.isClosed_of_isOpen _ hNo
  have hR : ∀ u : M.comap π, π u = 1 → (ψ : M.comap π → ℂ_[p]) u = 0 := by
    intro u hu
    have hK : (Subgroup.normalClosure (Set.range x)).topologicalClosure ≤
        AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.homKernelSubgroup p (M.comap π) ψ ψ.2 := by
      apply Subgroup.topologicalClosure_minimal _ _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.isClosed_homKernelSubgroup p _ hNc ψ ψ.2)
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro z hz
      obtain ⟨b, ⟨c, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hz
      obtain ⟨t, rfl⟩ := isConj_iff.1 hconj
      have hxc : π (x c) = 1 := (hker _).2
        (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨c, rfl⟩))
      have hzN : t * x c * t⁻¹ ∈ M.comap π := by
        rw [Subgroup.mem_comap, map_mul, map_mul, hxc, mul_one, map_inv, mul_inv_cancel]
        exact M.one_mem
      exact ⟨hzN, hψ ⟨_, hzN⟩ ⟨c, t, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩⟩
    obtain ⟨_, h0⟩ := hK ((hker u).1 hu)
    exact h0
  obtain ⟨φ, hφ, hφv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.exists_isHom_descend_of_vanishes_on_ker (p := p) π hπ hs M hM ψ ψ.2 hR
  exact ⟨⟨φ, hφ⟩, Subtype.ext (funext hφv)⟩

end
end AbsoluteGrothendieck.UniformWeights.CapU
