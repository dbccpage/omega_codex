import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.FreeSystem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses


namespace AbsoluteGrothendieck.W83.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_freeSys_top_atEveryPrime (X : CtxAtEveryPrime p) : ∃ (m : ℕ) (_ : m + 1 = 2 * X.g + X.n) (b : Fin m → (⊤ : Subgroup X.F)),
    FreeSys p ⊤ m b := by
  obtain ⟨H0, F, ρ, g, n, α, β, x, hyp, w01, good⟩ := X
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hyp.2.1.1; omega⟩
  exact ⟨g + g + m, by change _ = 2 * g + (m + 1); omega, _, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hyp.2.1⟩

end

end AbsoluteGrothendieck.W83.En
