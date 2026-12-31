import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.PreparedPair
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.CoefficientGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaugeBounds.DifferenceBound

open NumberField IsDedekindDomain RamanujanSelberg Matrix MeasureTheory Complex
open scoped Classical Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TestFunctionKernel

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → GodementJacquet.St_ht → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.FourierCoefficientSlowlyIncreasing → EisensteinSums.ArchimedeanKernelConvolution → KernelActionOnWhittakerAtInfinity := by
  intro hbas hcmp _ hmat hht hcoC hcoM hcvE k _ _ _ m r c ν _ β κ a hKD hk Φ hMG hInv g₀ hg₀ h
  have hC := hcmp k (m + 1)
  have H := hht k (m + 1)
  obtain ⟨K₀, K₁, hcv⟩ := hcvE k (m + 1) r ν κ (Nat.succ_pos _) hKD
  obtain ⟨hΦc, C, hCb⟩ := hMG
  have hlast := (hcv Φ C hΦc hCb).2.2.2.2.2.2.2 c 0
  obtain ⟨hWc, -, hWe, -⟩ := hcoC k (m + 1) c Φ (m + 1) hΦc hInv 0 (Nat.zero_le _)
  obtain ⟨-, C₁, hC₁⟩ := (hcoM k (m + 1) r c Φ 0 ⟨hΦc, C, hCb⟩).1
  have hcomm : ∀ u : GL (Fin (m + 1)) (EE k), g₀ * jE u = jE u * g₀ := by
    intro u
    apply hC.ext
    · rw [map_mul, map_mul, hg₀, one_mul, mul_one]
    · intro w
      rw [map_mul, map_mul, (hC.jE u).2 w, one_mul, mul_one]
  rw [hlast]
  have e : ∀ x, co c 0 Φ (g₀ * jE (up m.le_succ h) * jE x) = (fun y => co c 0 Φ (g₀ * jE y)) (up m.le_succ h * x) := by
    intro x
    show _ = co c 0 Φ (g₀ * jE (up m.le_succ h * x))
    rw [map_mul, mul_assoc]
  simp only [e]
  have p0 : 0 ≤ hh g₀ := le_trans zero_le_one (H.one g₀).1
  refine hk (fun y => co c 0 Φ (g₀ * jE y)) (|C₁| * (hh g₀ * 2) ^ r) (hWc.comp (continuous_const.mul hC.cont.2.1)) (fun x => ?_) (fun u x hu => ?_) h
  · have h1 : hh (g₀ * jE x) ≤ hh g₀ * 2 * nm x := by
      have := (H.one g₀).2.2.2 (jE x)
      rw [H.jE] at this
      have hn := GeneralLinearForms.Proofs₂.GaugeEstimate.one_le_archimedeanNorm x
      nlinarith
    have q0 : 0 ≤ hh (g₀ * jE x) := le_trans zero_le_one (H.one _).1
    calc ‖co c 0 Φ (g₀ * jE x)‖ ≤ C₁ * hh (g₀ * jE x) ^ r := hC₁ _
      _ ≤ |C₁| * hh (g₀ * jE x) ^ r := mul_le_mul_of_nonneg_right (le_abs_self C₁) (pow_nonneg q0 r)
      _ ≤ |C₁| * (hh g₀ * 2 * nm x) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 h1 r) (abs_nonneg _)
      _ = |C₁| * (hh g₀ * 2) ^ r * nm x ^ r := by rw [mul_pow]; ring
  · show co c 0 Φ (g₀ * jE (u * x)) = _ * co c 0 Φ (g₀ * jE x)
    rw [map_mul, ← mul_assoc, hcomm, mul_assoc, hWe _ _ (((hmat (Ad k) (m + 1)).z0 _).2.2.1.mp (GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient.unipotent_archEmbed hu)), GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient.superdiagonal_archEmbed hbas hcmp hmat]

end GeneralLinearForms.Proofs₂.TestFunctionKernel
