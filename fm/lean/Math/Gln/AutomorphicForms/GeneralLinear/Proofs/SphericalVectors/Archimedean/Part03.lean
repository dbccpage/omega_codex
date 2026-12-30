import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalThirdPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors

theorem model_update_of_sub {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (μ : Measure ℝ) {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k ℝ ι) (n : ℕ)
    (𝒰 : Submodule ℂ (AdelicBoundedContinuous k n)) (L : ι → List CharacterEntry) (i : ι) (X : List CharacterEntry) (hS : Sub μ n (((1 : ℤ) : ℝ)) X (L i))
    (hM : HasPrincipalSeriesWhittakerModel μ A 1 L 𝒰) : HasPrincipalSeriesWhittakerModel μ A 1 (Function.update L i X) 𝒰 := by
  obtain ⟨κ, hκ, h⟩ := hM
  refine ⟨κ, hκ, fun f hf => ?_⟩
  obtain ⟨f0, hf0, he⟩ := hS (f i) (by simpa using hf i)
  obtain ⟨v, hv, h1, h2, h3⟩ := h (Function.update f i f0) (fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hf0
    · simpa [Function.update_of_ne hj] using hf j)
  refine ⟨v, hv, h1, h2, fun y x hy => ?_⟩
  rw [h3 y x hy]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    rw [he]
  · simp only [Function.update_of_ne hj]

theorem main : GeneralLinearForms.ArchimedeanParameters.ModelWhittakerSquareIntegrability → GeneralLinearForms.ArchimedeanParameters.HeightBoundOfSquareIntegrability → GeneralLinearForms.ArchimedeanWhittaker.St_swap → GeneralLinearForms.ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → GeneralLinearForms.SphericalVectors.St_spA → GeneralLinearForms.SphericalVectors.SphericalVectorsAdjacentEntries → GeneralLinearForms.SphericalVectors.RealSphericalFormModel := by
  intro hun hht hsw hnu hspA hspB k _ _ _ _ μ ι _ A f M 𝒰 L i φ hμ hCS hM hlen hCl hFx x hx
  obtain ⟨ν, hν⟩ := hnu ℝ f.n
  have hc : (((1 : ℤ) : ℝ)) ≠ 0 := by norm_num
  have key : ∀ (m : ℕ) (L : ι → List CharacterEntry), HasPrincipalSeriesWhittakerModel μ A 1 L 𝒰 → (L i).length = f.n → ∀ (A' B : List CharacterEntry) (x : CharacterEntry), B.length = m →
      L i = A' ++ x :: B → -1 / 2 < x.2.re := by
    intro m
    induction m with
    | zero =>
      intro L hM hlen A' B x hB hL
      obtain rfl := List.length_eq_zero_iff.mp hB
      have h := hun k ℝ ι A μ hμ f ν M 𝒰 L 1 hν hCS (Or.inl rfl) hM i
      rw [hL] at h hlen
      exact hht ℝ μ hμ f.n ν _ A' x hν hc hlen fun g hg => (h g hg).1
    | succ m ih =>
      intro L hM hlen A' B x hB hL
      obtain ⟨x', B', rfl⟩ : ∃ x' B', B = x' :: B' := by
        cases B with
        | nil => simp at hB
        | cons a b => exact ⟨a, b, rfl⟩
      have hn : f.n = A'.length + B'.length + 2 := by
        rw [← hlen, hL]; simp; omega
      have hF := hspA k ℝ μ ι A f M 𝒰 L i φ hμ hCS hM hCl hFx
      have hLt : ¬ IsLinkedBelow ℝ x x' := fun h => by
        have h2 := hspB μ A' B' x x' hμ h
        rw [← hn, ← hL] at h2
        exact h2 hF
      have hS := hsw ℝ μ _ hμ hc A' B' x x' hLt
      rw [← hn, ← hL] at hS
      have hM' := model_update_of_sub μ A f.n 𝒰 L i _ hS hM
      refine ih _ hM' ?_ (A' ++ [x']) B' x (by simpa using hB) (by simp)
      rw [Function.update_self, ← hlen, hL]; simp
  obtain ⟨s, t, hst⟩ := List.append_of_mem hx
  exact key _ L hM hlen s t x rfl hst

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalThirdPart
