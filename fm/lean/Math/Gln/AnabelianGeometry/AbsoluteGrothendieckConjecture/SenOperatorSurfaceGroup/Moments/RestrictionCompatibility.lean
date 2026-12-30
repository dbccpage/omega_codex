import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.Moments.CosetTraceSum

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def eigenHomSet₂ (ρ : H0 →* MulAut F) (N : Subgroup F) : Set (ContinuousPadicComplexHoms p N) :=
  {φ | ∃ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    actionPreservesSubgroup p ρ H N ∧ isCyclotomicEigenHom p ρ N H k (φ : N → ℂ_[p])}

theorem span_eigenHomSet_eq_top₂ (ρ : H0 →* MulAut F) (N : Subgroup F) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hTh : ThSpec p ρ N Th) (hu : ∀ T, ThSpec p ρ N T → T = Th) :
    Submodule.span ℂ_[p] (eigenHomSet₂ p ρ N) = ⊤ := by
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℂ_[p] (eigenHomSet₂ p ρ N) := by
    by_contra h
    push_neg at h
    exact hne (eq_top_iff.mpr fun v _ => h v)
  obtain ⟨f, hfv, hle⟩ := Submodule.exists_le_ker_of_notMem hv
  have hD' : ThSpec p ρ N (Th + f.smulRight v) := by
    intro H k φ hH hH0 hK hE
    have h0 : f φ = 0 :=
      LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨H, k, hH, hH0, hK, hE⟩))
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, h0, zero_smul, add_zero]
    exact hTh H k φ hH hH0 hK hE
  have h1 : (Th + f.smulRight v) v = Th v := by rw [hu _ hD']
  rw [LinearMap.add_apply, LinearMap.smulRight_apply] at h1
  have h2 : f v • v = 0 := by
    have := congrArg (· - Th v) h1
    simpa using this
  rcases smul_eq_zero.mp h2 with h | h
  · exact hfv h
  · exact hv (h ▸ Submodule.zero_mem _)

theorem senOperator_comp_surfaceRestrictHoms (ρ : H0 →* MulAut F) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (N N' : Subgroup F) (h : N' ≤ N)
    (hN' : IsOpen (N' : Set F)) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (Th' : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N')) (hTh : ThSpec p ρ N Th)
    (hu : ∀ T, ThSpec p ρ N T → T = Th) (hTh' : ThSpec p ρ N' Th') :
    Th'.comp (surfaceRestrictHoms p h) = (surfaceRestrictHoms p h).comp Th := by
  refine LinearMap.ext_on (span_eigenHomSet_eq_top₂ p ρ N Th hTh hu) ?_
  rintro φ ⟨H, k, hH, hH0, hK, hE⟩
  obtain ⟨H', hH'o, -, hK', -⟩ := hG1 N' hN'
  have hopen : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hH.inter hH'o
  have hKeep : actionPreservesSubgroup p ρ (H ⊓ H') N' := fun σ hσ u => hK' σ (Subgroup.mem_inf.1 hσ).2 u
  have hEig : isCyclotomicEigenHom p ρ N' (H ⊓ H') k ((surfaceRestrictHoms p h φ : ContinuousPadicComplexHoms p N') : N' → ℂ_[p]) :=
    And.intro (surfaceRestrictHoms p h φ).2 (fun σ hσ u hu' =>
      And.right hE σ (Subgroup.mem_inf.1 hσ).1 (Subgroup.inclusion h u) (h hu'))
  show Th' (surfaceRestrictHoms p h φ) = surfaceRestrictHoms p h (Th φ)
  rw [hTh' _ k _ hopen (inf_le_left.trans hH0) hKeep hEig, hTh H k φ hH hH0 hK hE, map_smul]

end
end
end AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
