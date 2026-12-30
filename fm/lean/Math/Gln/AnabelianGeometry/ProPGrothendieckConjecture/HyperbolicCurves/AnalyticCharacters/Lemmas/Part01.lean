import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter
open scoped Matrix
theorem c0_holds : C0 := by
  intro C _ _ r K ok ζ b h
  let f : Module.End C (Fin r → C) := b.vecMulLinear
  have fin : (insert 0 (setOf f.HasEigenvalue)).Finite := f.finite_hasEigenvalue.insert 0
  obtain ⟨c, -, k⟩ : ∃ c ∈ insert 0 (setOf f.HasEigenvalue), ∃ᶠ z in K.𝓩, K.y ζ z ᵥ* b = c • K.y ζ z := by
    by_contra! n
    refine h (((eventually_all_finite fin).2 n).mono fun z o ⟨c, e⟩ => ?_)
    by_cases y : K.y ζ z = 0
    · exact o 0 (.inl rfl) (by simp [y])
    · exact o c (.inr (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, y⟩)) e
  have e : ∀ (v : Fin r → C) j, MvPolynomial.eval v (∑ i, .X i * .C (b i j) - .C c * .X j) = (v ᵥ* b) j - (c • v) j := fun v j => by
    simp [Matrix.vecMul, dotProduct]
  refine ⟨c, fun z => funext fun j => sub_eq_zero.1 ?_⟩
  rw [← e]
  exact ok.zz ζ _ (k.mono fun z o => by rw [e, o, sub_self]) z
end ProPGrothendieck.HyperbolicCurves
