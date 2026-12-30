import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShiftedListKernels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.St_kl → KernelsOfShiftedList := by
  intro hch hkd hcv hkl 𝕜 _ _ _ μ hμ i k₀ x L hk₀
  obtain ⟨-, -, -, hc4, hc5, -, -, hc8⟩ := hch 𝕜
  obtain ⟨c, -, K⟩ := hkl 𝕜 μ hμ
  have hk₁ : IsRapidDecayAtZeroAndInfinity fun u : 𝕜ˣ => k₀ u * ch x u := (hc8 k₀ hk₀).1 x
  have hne : ∀ t : 𝕜ˣ, ch x t ≠ 0 := fun t => ((hc4 x).2.2 t t).2.1
  induction L with
  | nil =>
    constructor <;> (funext t; simp only [List.map_nil, leftListKernel, rightListKernel]; rw [mul_div_assoc, div_self (hne t), mul_one])
  | cons y L ih =>
    have e1 : i + (y + x).1 = i + x.1 + y.1 := by simp only [Prod.fst_add]; ring
    have KB := K (i + x.1) _ hk₁ L
    have FiniteOrbitsTranscendenceOne : IsRapidDecayAtZeroAndInfinity fun t : 𝕜ˣ => leftFactorKernel (i + x.1 + y.1) t / ch y t := (hc8 _ (hkd 𝕜 (i + x.1 + y.1)).1).2.1 y
    have KAR : IsRapidDecayAtZeroAndInfinity fun t : 𝕜ˣ => rightFactorKernel (i + x.1 + y.1) t / ch y t := (hc8 _ (hkd 𝕜 (i + x.1 + y.1)).2.1).2.1 y
    constructor
    · funext t
      simp only [List.map_cons, leftListKernel]
      rw [ih.1, ((hcv 𝕜 μ hμ _ _ FiniteOrbitsTranscendenceOne KB.1).2.2.2.2.1 x t), e1]
      congr 2
      funext u
      rw [hc5 y x u, div_div]
    · funext t
      simp only [List.map_cons, rightListKernel]
      rw [ih.2, ((hcv 𝕜 μ hμ _ _ KAR KB.2.1).2.2.2.2.1 x t), e1]
      congr 2
      funext u
      rw [hc5 y x u, div_div]

end GeneralLinearForms.Proofs₂.ShiftedListKernels
