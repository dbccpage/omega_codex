import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.MeasureParts

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section tr
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def homeomorphPullback₂ (η : X ≃ₜ Y) (f : locallyConstantModP p Y) : locallyConstantModP p X := LocallyConstant.comap ⟨η, η.continuous⟩ f

theorem homeomorphPullback_apply (η : X ≃ₜ Y) (f : locallyConstantModP p Y) (x : X) : homeomorphPullback₂ p η f x = f (η x) := rfl

theorem homeomorphPullback_symm_pullback (η : X ≃ₜ Y) (f : locallyConstantModP p Y) : homeomorphPullback₂ p η.symm (homeomorphPullback₂ p η f) = f := by
  ext z
  simp [homeomorphPullback_apply]

theorem homeomorphPullback_pullback_symm (η : X ≃ₜ Y) (f : locallyConstantModP p X) : homeomorphPullback₂ p η (homeomorphPullback₂ p η.symm f) = f := by
  ext z
  simp [homeomorphPullback_apply]

def measureTransport (η : X ≃ₜ Y) (μ : measureModP p Y) : measureModP p X :=
  μ.comp (LocallyConstant.comapₗ (ZMod p) ⟨η.symm, η.symm.continuous⟩)

theorem measureTransport_apply (η : X ≃ₜ Y) (μ : measureModP p Y) (f : locallyConstantModP p X) :
    measureTransport p η μ f = μ (homeomorphPullback₂ p η.symm f) := rfl

theorem measureTransport_add (η : X ≃ₜ Y) (μ ν : measureModP p Y) : measureTransport p η (μ + ν) = measureTransport p η μ + measureTransport p η ν := rfl

theorem measureTransport_sub (η : X ≃ₜ Y) (μ ν : measureModP p Y) : measureTransport p η (μ - ν) = measureTransport p η μ - measureTransport p η ν := rfl

theorem measureTransport_measureTransport_symm (η : X ≃ₜ Y) (μ : measureModP p X) : measureTransport p η (measureTransport p η.symm μ) = μ := by
  ext f
  rw [measureTransport_apply, measureTransport_apply]
  congr 1
  ext z
  simp [homeomorphPullback_apply]

theorem measureTransport_symm_measureTransport (η : X ≃ₜ Y) (μ : measureModP p Y) : measureTransport p η.symm (measureTransport p η μ) = μ := by
  ext f
  rw [measureTransport_apply, measureTransport_apply]
  congr 1
  ext z
  simp [homeomorphPullback_apply]

theorem eq_of_measureTransport_eq (η : X ≃ₜ Y) {μ ν : measureModP p Y} (h : measureTransport p η μ = measureTransport p η ν) : μ = ν := by
  rw [← measureTransport_symm_measureTransport p η μ, h, measureTransport_symm_measureTransport]

variable {G G' : Type} [Group G] [Group G'] [MulAction G X] [ContinuousConstSMul G X]
  [MulAction G' Y] [ContinuousConstSMul G' Y]

theorem measureTransport_measureTranslate (η : X ≃ₜ Y) (θ : G → G') (h : ∀ g x, η (g • x) = θ g • η x) (g : G)
    (μ : measureModP p Y) : measureTransport p η (measureSmul p (θ g) μ) = measureSmul p g (measureTransport p η μ) := by
  ext f
  rw [measureTransport_apply, measureTranslate_apply, measureTranslate_apply, measureTransport_apply]
  congr 1
  ext z
  show f (η.symm (θ g • z)) = f (g • η.symm z)
  congr 1
  rw [Homeomorph.symm_apply_eq, h, Homeomorph.apply_symm_apply]

theorem measureTransport_coboundary (η : X ≃ₜ Y) (θ : G → G') (h : ∀ g x, η (g • x) = θ g • η x) (g : G)
    (m : measureModP p Y) : measureTransport p η (measureCoboundary p m (θ g)) = measureCoboundary p (measureTransport p η m) g := by
  simp only [measureCoboundary]
  rw [measureTransport_sub, measureTransport_measureTranslate p η θ h]
end tr
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
