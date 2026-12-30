import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.CompactKernels

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityKernelPolynomials
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cc_sum (c : ℕ → ℂ) (f : ℕ → GL (Fin n) 𝕜 → ℂ) (hf : ∀ m, IsContinuousCompactSupport₁₁ (f m)) (s : Finset ℕ) : IsContinuousCompactSupport₁₁ fun x => ∑ m ∈ s, c m * f m x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp only [Finset.sum_empty]; exact continuous_const, by simp only [Finset.sum_empty]; exact HasCompactSupport.zero⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(continuous_const.mul (hf a).1).add ih.1, HasCompactSupport.add ((hf a).2.mul_left (f := fun _ => c a)) ih.2⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (η : Measure (GL (Fin n) 𝕜)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
  (hIG : ∀ F : GL (Fin n) 𝕜 → ℂ, (IGc μ F ↔ Integrable F η) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂η)
  (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) (ε : GL (Fin n) 𝕜 → ℂ) (he : Continuous ε) (b b' : GL (Fin n) 𝕜 → ℂ) (hb : IsContinuousCompactSupport₁₁ b) (hb' : IsContinuousCompactSupport₁₁ b')

include hIG hν he hb in
theorem exists_kernel_iterate_rightConvolution (m : ℕ) : ∃ J, IsContinuousCompactSupport₁₁ J ∧ ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (h : H → ℂ), (∀ g, Continuous fun x => h (g * j x)) →
    (Rb μ j b)^[m + 1] (eK ν j ε h) = Rb μ j J h := by
  induction m with
  | zero =>
    have hA := rightConvolution_compactAverage μ η hIG ν hν ε he b hb
    exact ⟨_, hA.1, fun H _ j h hh => funext fun g => (hA.2 H j h hh g).2⟩
  | succ m ih =>
    obtain ⟨J, hJ, hJe⟩ := ih
    have hB := rightConvolution_rightConvolution μ η hIG J hJ b hb
    refine ⟨_, hB.1, fun H _ j h hh => ?_⟩
    rw [Function.iterate_succ_apply', hJe H j h hh]
    exact funext fun g => (hB.2 H j h hh g).2

include hIG hν he hb hb' in
theorem exists_kernel_rightConvolution_iterate (m : ℕ) : ∃ K, IsContinuousCompactSupport₁₁ K ∧ ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (h : H → ℂ), (∀ g, Continuous fun x => h (g * j x)) → ∀ g,
    Integrable (fun x => b' x * ((Rb μ j b)^[m] (eK ν j ε h)) (g * j x)) η ∧ Rb μ j b' ((Rb μ j b)^[m] (eK ν j ε h)) g = Rb μ j K h g := by
  cases m with
  | zero =>
    have hA := rightConvolution_compactAverage μ η hIG ν hν ε he b' hb'
    exact ⟨_, hA.1, fun H _ j h hh g => hA.2 H j h hh g⟩
  | succ m =>
    obtain ⟨J, hJ, hJe⟩ := exists_kernel_iterate_rightConvolution μ η hIG ν hν ε he b hb m
    have hB := rightConvolution_rightConvolution μ η hIG J hJ b' hb'
    refine ⟨_, hB.1, fun H _ j h hh g => ?_⟩
    rw [hJe H j h hh]
    exact hB.2 H j h hh g

include hIG hν he hb hb' in
theorem fin (q : ℂ[X]) : ∃ F : GL (Fin n) 𝕜 → ℂ, IsRapidlyIntegrableKernel μ F ∧
    ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (h : H → ℂ), (∀ g, Continuous fun x => h (g * j x)) → ∀ g, Rb μ j F h g = Rb μ j b' (qR μ j q b (eK ν j ε h)) g := by
  choose K hK hM using exists_kernel_rightConvolution_iterate μ η hIG ν hν ε he b b' hb hb'
  refine ⟨fun x => ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * K m x, admissibleKernel_of_compactlySupported μ η hIG _ (cc_sum _ K hK _), fun H _ j h hh g => ?_⟩
  show GeneralLinearIntegral μ (fun x => (∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * K m x) * h (g * j x)) =
    GeneralLinearIntegral μ (fun x => b' x * ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * ((Rb μ j b)^[m] (eK ν j ε h)) (g * j x))
  rw [(hIG _).2, (hIG _).2]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum, integral_finset_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∫ x, q.coeff m * K m x * h (g * j x) ∂η = q.coeff m * ∫ x, K m x * h (g * j x) ∂η := by
      rw [← integral_const_mul]; simp only [mul_assoc]
    have h2 : ∫ x, b' x * (q.coeff m * ((Rb μ j b)^[m] (eK ν j ε h)) (g * j x)) ∂η = q.coeff m * ∫ x, b' x * ((Rb μ j b)^[m] (eK ν j ε h)) (g * j x) ∂η := by
      rw [← integral_const_mul]; simp only [mul_left_comm]
    have h3 := (hM m H j h hh g).2
    unfold Rb at h3
    rw [(hIG _).2, (hIG _).2] at h3
    rw [h1, h2]
    congr 1
    exact h3.symm
  · intro m _
    have := ((hM m H j h hh g).1).const_mul (q.coeff m)
    refine this.congr (ae_of_all _ fun x => ?_)
    show q.coeff m * (b' x * _) = b' x * (q.coeff m * _)
    ring
  · intro m _
    have : Integrable (fun x => K m x * h (g * j x)) η := ((hK m).1.mul (hh g)).integrable_of_hasCompactSupport (hK m).2.mul_right
    refine (this.const_mul (q.coeff m)).congr (ae_of_all _ fun x => ?_)
    show q.coeff m * (K m x * _) = q.coeff m * K m x * _
    ring

theorem main : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → BumpCompositionIsKernelOperator := by
  intro _ 𝕜 _ _ _ μ n ν β β' q ε hμ hν hβ hβ' he
  obtain ⟨η, h1, h2, _, hIG⟩ := hg 𝕜 μ hμ n
  exact fin μ η hIG ν hν ε he _ _ (cc_of _ hβ.1) (cc_of _ hβ'.1) q

end GeneralLinearForms.Proofs₂.AdmissibilityKernelPolynomials
