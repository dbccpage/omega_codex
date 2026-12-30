import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem trace_eq_of_range_le_of_comm {A B : Type} [AddCommGroup A] [Module ℂ_[p] A] [FiniteDimensional ℂ_[p] A]
    [AddCommGroup B] [Module ℂ_[p] B] [FiniteDimensional ℂ_[p] B] (ι : A →ₗ[ℂ_[p]] B)
    (hι : Function.Injective ι) (fA : Module.End ℂ_[p] A) (fB : Module.End ℂ_[p] B)
    (hcomm : ∀ a, fB (ι a) = ι (fA a)) (hr : ∀ b, fB b ∈ LinearMap.range ι) :
    LinearMap.trace ℂ_[p] A fA = LinearMap.trace ℂ_[p] B fB := by
  let e := LinearEquiv.ofInjective ι hι
  let g : B →ₗ[ℂ_[p]] A := e.symm.toLinearMap ∘ₗ fB.codRestrict (LinearMap.range ι) hr
  have h1 : ι ∘ₗ g = fB := by
    ext b
    show ι (e.symm ⟨fB b, hr b⟩) = fB b
    rw [← LinearEquiv.ofInjective_apply (f := ι) (h := hι), LinearEquiv.apply_symm_apply]
  have h2 : g ∘ₗ ι = fA := by
    ext a
    apply hι
    show ι (e.symm ⟨fB (ι a), hr _⟩) = ι (fA a)
    rw [← LinearEquiv.ofInjective_apply (f := ι) (h := hι), LinearEquiv.apply_symm_apply]
    exact hcomm a
  rw [← h1, ← h2, LinearMap.trace_comp_comm']

end
end AbsoluteGrothendieck.UniformWeights.CapU
