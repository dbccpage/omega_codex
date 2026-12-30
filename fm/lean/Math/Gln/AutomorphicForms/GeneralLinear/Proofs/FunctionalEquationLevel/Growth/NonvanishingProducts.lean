import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.PairGroupings.NormPowerHolomorphy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FunctionalEquationLevel GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.DirichletMeans

theorem far_ne {ι : Type} [Fintype ι] (helz : EisensteinSums.RealGammaFactorsNoZerosFar) (L : ι → Multiset CharacterEntry) :
    (fun s => ∏ i, GaussianGammaProductLeft ℝ (L i) s) ≠ 0 ∧ (fun s => ∏ i, GaussianGammaProductRight ℝ (L i) s) ≠ 0 := by
  choose σ h1 h2 using fun i => helz (L i)
  have hx : ∀ i, σ i < ∑ i, |σ i| + 1 := fun i => by
    have := Finset.single_le_sum (f := fun i => |σ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have := le_abs_self (σ i)
    linarith
  constructor
  · intro h
    have := congrFun h ((∑ i, |σ i| + 1 : ℝ) : ℂ)
    simp only [Pi.zero_apply, Finset.prod_eq_zero_iff] at this
    obtain ⟨i, -, hi⟩ := this
    exact h1 i _ (by rw [Complex.ofReal_re]; exact hx i) hi
  · intro h
    have := congrFun h ((-(∑ i, |σ i| + 1) : ℝ) : ℂ)
    simp only [Pi.zero_apply, Finset.prod_eq_zero_iff] at this
    obtain ⟨i, -, hi⟩ := this
    exact h2 i _ (by rw [Complex.ofReal_re]; linarith [hx i]) hi

end GeneralLinearForms.Proofs₂.FunctionalEquationGrowth
