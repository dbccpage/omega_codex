import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel

open scoped Classical

namespace GeneralLinearForms.Proofs₂.WhittakerMultiplicativity
open GeneralLinearForms.ArchimedeanModels

theorem main : St_mul := by
  intro ι _ V _ _ D l Φ he hΦ
  choose e heD he1 using he
  have one : ∀ φ, (∀ i, φ i ∈ D i) → ∀ i, ∀ w ∈ D i, Φ (Function.update φ i w) = l i w * Φ (Function.update φ i (e i)) := by
    intro φ hφ i w hw
    obtain ⟨a, ha⟩ := hΦ φ hφ i
    rw [ha w hw, ha (e i) (heD i), he1 i, mul_one, mul_comm]
  refine ⟨Φ e, fun φ hφ => ?_⟩
  have key : ∀ S : Finset ι, Φ φ = (∏ i ∈ S, l i (φ i)) * Φ (fun i => if i ∈ S then e i else φ i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      have hψ : ∀ i, (fun i => if i ∈ S then e i else φ i) i ∈ D i := by
        intro i
        by_cases h : i ∈ S
        · simp only [h, if_true]; exact heD i
        · simp only [h, if_false]; exact hφ i
      have h1 := one _ hψ j (φ j) (hφ j)
      have e1 : Function.update (fun i => if i ∈ S then e i else φ i) j (φ j) = fun i => if i ∈ S then e i else φ i := by
        funext i
        by_cases h : i = j
        · subst h; simp [hj]
        · simp [Function.update_of_ne h]
      have e2 : Function.update (fun i => if i ∈ S then e i else φ i) j (e j) = fun i => if i ∈ insert j S then e i else φ i := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · simp [Function.update_of_ne h, Finset.mem_insert, h]
      rw [e1, e2] at h1
      rw [ih, h1, Finset.prod_insert hj]
      ring
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  rw [this, mul_comm]

end GeneralLinearForms.Proofs₂.WhittakerMultiplicativity
