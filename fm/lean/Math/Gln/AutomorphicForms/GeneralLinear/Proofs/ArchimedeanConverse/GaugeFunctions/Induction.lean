import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.TranslatesAndCutoffs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeFunctionInduction
open GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

theorem ind {ι X : Type} [Fintype ι] [DecidableEq ι] (P : (ι → X) → Prop) (N G : ι → X → Prop)
    (step : ∀ w τ, P w → N τ (w τ) → ∃ W', P (Function.update w τ W') ∧ G τ W') (w₀ : ι → X) (h0 : P w₀) (hN : ∀ τ, N τ (w₀ τ)) :
    ∃ w, P w ∧ ∀ τ, G τ (w τ) := by
  have key : ∀ s : Finset ι, ∃ w, P w ∧ (∀ τ ∈ s, G τ (w τ)) ∧ ∀ τ ∉ s, N τ (w τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨w₀, h0, by simp, fun τ _ => hN τ⟩
    | insert τ s hτ ih =>
      obtain ⟨w, hP, hG, hN'⟩ := ih
      obtain ⟨W', h1, h2⟩ := step w τ hP (hN' τ hτ)
      refine ⟨Function.update w τ W', h1, fun τ' hτ' => ?_, fun τ' hτ' => ?_⟩
      · by_cases e : τ' = τ
        · subst e; rw [Function.update_self]; exact h2
        · rw [Function.update_of_ne e]; exact hG τ' ((Finset.mem_insert.1 hτ').resolve_left e)
      · have e : τ' ≠ τ := fun e => hτ' (by rw [e]; exact Finset.mem_insert_self _ _)
        rw [Function.update_of_ne e]
        exact hN' τ' fun h => hτ' (Finset.mem_insert_of_mem h)
  obtain ⟨w, hP, hG, -⟩ := key Finset.univ
  exact ⟨w, hP, fun τ => hG τ (Finset.mem_univ τ)⟩

theorem transposeInverse_one_eq {R : Type} [CommRing R] {n : ℕ} : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by
  apply Units.ext
  show ((1 : GL (Fin n) R).inv)ᵀ = 1
  simp

theorem main : FactorisableVectorRealTranslate → FactorisableVectorCutoff → FactorisableVectorDualCutoff → FactorisableVectorForGivenLists := by
  intro hT hC hD k _ _ _ _ A m S M a β κ hA hlen ⟨w₀, Θ₀, h0, hne⟩
  refine ⟨hlen, fun w ⟨Θ, hΘ⟩ τ => ⟨(hΘ.2.2.2.2.2.2.2.2.2 τ).1.1, (hΘ.2.2.2.2.2.2.2.2.2 τ).2⟩, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨w, hw, hG⟩ := ind (fun w => ∃ Θ, IsFactorisableAutomorphic (n := m + 1) A S M a β κ w Θ) (fun _ W => W 1 ≠ 0)
      (fun _ W => ∃ a₁ : GL (Fin m) ℝ → ℂ, Cta ε a₁ ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ h, W (up m.le_succ h) = c * a₁ h)
      (fun w τ ⟨Θ, hΘ⟩ hn => by
        obtain ⟨W', Θ', a₁, c, g1, g2, g3, g4⟩ := hC k A m S M a β κ w Θ τ ε hA hΘ hn hε
        exact ⟨W', ⟨Θ', g1⟩, a₁, g2, c, g3, g4⟩) w₀ ⟨Θ₀, h0⟩ hne
    choose a₁ ha using hG
    exact ⟨w, hw, a₁, ha⟩
  · obtain ⟨w, hw, hG⟩ := ind (fun w => ∃ Θ, IsFactorisableAutomorphic (n := m + 1) A S M a β κ w Θ) (fun _ W => W 1 ≠ 0)
      (fun _ W => ∃ a₁ : GL (Fin m) ℝ → ℂ, Cta ε a₁ ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ h, dl W (up m.le_succ h) = c * conj (a₁ h))
      (fun w τ ⟨Θ, hΘ⟩ hn => by
        have t1 := hT k A m S M a β κ w Θ τ (wl (m + 1))⁻¹ hA hΘ
        have t2 : dl (Function.update w τ (fun g => w τ (g * (wl (m + 1))⁻¹)) τ) 1 ≠ 0 := by
          rw [Function.update_self]
          show w τ (wl (m + 1) * transposeInverse₃ 1 * (wl (m + 1))⁻¹) ≠ 0
          rw [transposeInverse_one_eq, mul_one, mul_inv_cancel]
          exact hn
        obtain ⟨W', Θ', a₁, c, g1, g2, g3, g4⟩ := hD k A m S M a β κ _ _ τ ε hA t1 t2 hε
        rw [Function.update_idem] at g1
        exact ⟨W', ⟨Θ', g1⟩, a₁, g2, c, g3, g4⟩) w₀ ⟨Θ₀, h0⟩ hne
    choose a₁ ha using hG
    exact ⟨w, hw, a₁, ha⟩

end GeneralLinearForms.Proofs₂.GaugeFunctionInduction
