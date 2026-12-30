import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReciprocalGammaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem norm_multiset_prod_le_pow_card₃ {ι : Type} (P : Multiset ι) (f : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ x ∈ P, ‖f x‖ ≤ M) : ‖(P.map f).prod‖ ≤ M ^ P.card := by
  induction P using Multiset.induction with
  | empty => simp
  | cons a P ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (h a (Multiset.mem_cons_self a P)) (norm_nonneg _) (pow_nonneg hM _)

theorem main : ArchimedeanWhittakerIntegrals.InvGammaStripBound → ReciprocalGammaGrowthInStrips := by
  intro hig k R a b
  obtain ⟨C₀, hC₀⟩ := hig (a - |R|) (b + |R|)
  set C₁ : ℝ := 2⁻¹ * (2 * Real.pi) ^ (b + |R|) * (|C₀| * Real.exp (Real.pi * |R|)) with hC₁
  have h2p : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have h2p0 : (0 : ℝ) < 2 * Real.pi := by linarith
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨C₁ ^ k, k * Real.pi, fun P s hk hP hs1 hs2 => ?_⟩
  have hfac : ∀ p ∈ P, ‖(Gammaℂ (s + p))⁻¹‖ ≤ C₁ * Real.exp (Real.pi * |s.im|) := by
    intro p hp
    have hpR : ‖p‖ ≤ |R| := le_trans (hP p hp) (le_abs_self R)
    have hre : |p.re| ≤ |R| := le_trans (Complex.abs_re_le_norm p) hpR
    have him : |p.im| ≤ |R| := le_trans (Complex.abs_im_le_norm p) hpR
    have r1 := abs_le.mp hre
    have g := hC₀ (s + p) (by rw [add_re]; linarith) (by rw [add_re]; linarith)
    have e1 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [Gammaℂ_def, mul_inv, mul_inv, norm_mul, norm_mul, ← Complex.cpow_neg, neg_neg, e1, Complex.norm_cpow_eq_rpow_re_of_pos h2p0]
    have n2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
    rw [n2]
    have b1 : (2 * Real.pi) ^ (s + p).re ≤ (2 * Real.pi) ^ (b + |R|) := Real.rpow_le_rpow_of_exponent_le h2p (by rw [add_re]; linarith)
    have b2 : ‖(Complex.Gamma (s + p))⁻¹‖ ≤ |C₀| * Real.exp (Real.pi * |R|) * Real.exp (Real.pi * |s.im|) := by
      refine le_trans g ?_
      have : |(s + p).im| ≤ |s.im| + |R| := by rw [add_im]; exact le_trans (abs_add_le _ _) (by linarith)
      calc C₀ * Real.exp (Real.pi * |(s + p).im|) ≤ |C₀| * Real.exp (Real.pi * (|s.im| + |R|)) := by
            gcongr
            exact le_abs_self C₀
        _ = _ := by rw [mul_add, Real.exp_add]; ring
    calc 2⁻¹ * (2 * Real.pi) ^ (s + p).re * ‖(Complex.Gamma (s + p))⁻¹‖ ≤ 2⁻¹ * (2 * Real.pi) ^ (b + |R|) * (|C₀| * Real.exp (Real.pi * |R|) * Real.exp (Real.pi * |s.im|)) := by
          gcongr
      _ = _ := by rw [hC₁]; ring
  have := norm_multiset_prod_le_pow_card₃ P (fun p => (Gammaℂ (s + p))⁻¹) _ (by positivity) hfac
  unfold rg
  refine le_trans this ?_
  rw [hk, mul_pow, ← Real.exp_nat_mul]
  apply le_of_eq; congr 2; ring

end GeneralLinearForms.Proofs₂.ReciprocalGammaBound
