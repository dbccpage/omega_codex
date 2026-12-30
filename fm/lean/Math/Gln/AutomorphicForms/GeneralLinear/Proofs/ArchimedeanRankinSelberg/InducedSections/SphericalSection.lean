import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.ScalarMultiples

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalInducedSection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.FunctionalEquationScaling

theorem getD_ofFn_eq {n : ℕ} (φ : Fin n → CharacterEntry) (i : Fin n) : (List.ofFn φ).getD i.val 0 = φ i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

theorem main : JacquetFunctionals.St_flat → ArchimedeanRankinSelberg.St_sph := by
  intro hflat n E
  set L₀ : List CharacterEntry := List.ofFn fun i : Fin n => ((0 : ℤ), -(((n : ℂ) - 1) / 2 - i.val)) with hL₀
  have h1 : (fun _ : GL (Fin n) ℝ => (1 : ℂ)) ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L₀ := by
    refine ⟨fun g => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩, fun y t g _ => ?_⟩
    rw [mul_one, Finset.prod_eq_one]
    intro i _
    rw [hL₀, getD_ofFn_eq]
    simp only [ArchimedeanWhittaker.ch, mp, zpow_zero, one_mul, ← Complex.exp_add]
    rw [← add_mul]; simp
  obtain ⟨F, -, -, hm, hv⟩ := hflat ℝ n L₀ (fun i => (E i.val : ℂ) + (((n : ℂ) - 1) / 2 - i.val)) _ h1
  refine ⟨F 1, ?_, fun y t o hy ho => ?_⟩
  · have := hm 1
    have e : auxiliaryItem₄ L₀ ((1 : ℂ) • fun i : Fin n => (E i.val : ℂ) + (((n : ℂ) - 1) / 2 - i.val)) = List.ofFn fun i : Fin n => ((0 : ℤ), (E i.val : ℂ)) := by
      unfold auxiliaryItem₄
      congr 1; funext i
      rw [hL₀, getD_ofFn_eq]
      simp
      ring
    rwa [e] at this
  · rw [hv 1 y t o hy ho, one_mul, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mpr _ (modulus_unit_pos _)]
    congr 1; push_cast; ring

end GeneralLinearForms.Proofs₂.SphericalInducedSection
