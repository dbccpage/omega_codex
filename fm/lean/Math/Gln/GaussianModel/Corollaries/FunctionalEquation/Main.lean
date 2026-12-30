import Gln.GaussianModel.Corollaries.FunctionalEquation.CuspFormSums

namespace ModelCorollaries.Statement

open Filter
open AutomorphicGLn.Statement (Forms RationalCuspForms AllForms AllSatisfyClassicalTheorems IsImaginaryQuadratic)

theorem equations_quadratic {E : Type} [Field E] [NumberField E] (c : ConverseForms) [IsImaginaryQuadratic E] {F : Forms E} (known : F.SatisfiesClassicalTheorems) :
    Equations E := fun L _ _ Θ h α r => by
  obtain ⟨P⟩ := known.1
  obtain ⟨τ, one⟩ : ∃ τ, ∀ᶠ v in cofinite, F.α τ v = {1} := by
    obtain ⟨Z, K, Λ, -⟩ := r
    obtain ⟨l, -, e⟩ := c h known (α := fun _ => {1}) ⟨Z, K, Λ, 1, 1, .of_forall fun _ _ _ => by simpa [Matrix.charpoly_one] using Polynomial.roots_X_sub_C (1 : ℂ)⟩
    obtain ⟨τ, m⟩ := Multiset.exists_mem_of_ne_zero (s := l) (by rintro rfl; simpa using e.exists)
    refine ⟨τ, e.mono fun v e => (Multiset.le_singleton.1 (e ▸ Multiset.le_bind (f := (F.α · v)) l m)).resolve_left ?_⟩
    exact Multiset.card_pos.1 (P.card_α τ v ▸ P.rank_pos τ)
  have all (l : Multiset F.Form) : Equation.Completes fun v => l.bind (F.α · v) := by
    induction l using Multiset.induction with
    | empty => exact Equation.completes_zero
    | cons σ l ih => simpa using (Equation.quadratic P one σ).add ih
  obtain ⟨l, -, e⟩ := c h known r
  obtain ⟨N, β, μ, q, ξ, k, c, -⟩ := all l
  exact ⟨N, β, μ, q, ξ, EventuallyEq.trans k (.symm e), c⟩

theorem equations_rational (c : ConverseRational) {Q : RationalCuspForms} {F : AllForms} (known : AllSatisfyClassicalTheorems Q F) : Equations ℚ := fun _ _ _ _ h _ r =>
  have ⟨l, _, e⟩ := c h known r
  have ⟨N, μ, q, ξ, c⟩ := Equation.rational known.1 l
  ⟨N, _, μ, q, ξ, EventuallyEq.symm e, c⟩

end ModelCorollaries.Statement
