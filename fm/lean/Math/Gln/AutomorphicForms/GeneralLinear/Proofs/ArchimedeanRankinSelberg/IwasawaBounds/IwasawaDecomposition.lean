import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : JacquetFunctionals.St_k2 → JacquetFunctionals.IwasawaModuliSmoothLog → IwasawaDecompositionBounds₂ := by
  intro hk2 hkiw 𝕜 _ n
  obtain ⟨hc, h2, h3⟩ := hk2 𝕜 n
  obtain ⟨τ, -, -, hτ⟩ := hkiw 𝕜 n
  have h1 : IsUnitaryGL (1 : GL (Fin n) 𝕜) := by simp [IsUnitaryGL]
  refine ⟨hc, h1, fun o ho => ⟨(h2 o o ho ho).1, ?_, (h2 o o ho ho).2.1, fun o' ho' => (h2 o o' ho ho').2.2⟩, h3, ?_⟩
  · have h : o.val * o.val.conjTranspose = 1 := ho
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
    have hn := congrArg norm hd
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg o.val.det]
  · intro y y' t t' o o' hy hy' ho ho' he j
    rw [← hτ y t o hy ho j, he, hτ y' t' o' hy' ho' j]

end GeneralLinearForms.Proofs₂.ArchimedeanIwasawaDecomposition
