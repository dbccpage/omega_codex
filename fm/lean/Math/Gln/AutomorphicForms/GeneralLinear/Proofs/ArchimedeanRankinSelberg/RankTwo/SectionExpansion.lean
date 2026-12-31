import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.RankTwo.BruhatDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound

theorem shape (x : ℤ × ℂ) {f : GL (Fin 2) ℝ → ℂ} (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := 2) (pr x)) (o : GL (Fin 2) ℝ) (y : ℝ) (hy : y ≠ 0) :
    f (wl 2 * nu y * o) = (-1) ^ (x.1.natAbs + 1) * (y : ℂ) ^ ((x.1.natAbs : ℤ) - 1) * f (1 * nl y⁻¹ * o) := by
  have h1 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy)
  rw [bruhat y hy h1, mul_assoc _ (nl y⁻¹) o, hf.2 _ _ _ (uni_nu _), Fin.prod_univ_two, ← scal x.1.natAbs x.2 y hy h1, one_mul]
  congr 1
  have e0 : (((2 : ℕ) : ℂ) - 1) / 2 - (((0 : Fin 2) : ℕ) : ℂ) = 1 / 2 := by norm_num
  have e1 : (((2 : ℕ) : ℂ) - 1) / 2 - (((1 : Fin 2) : ℕ) : ℂ) = -1 / 2 := by norm_num
  rw [e0, e1]
  simp [pr]

theorem main : JacquetFunctionals.St_k1 → JacquetFunctionals.LieDerivativeRules → JacquetFunctionals.ChainRuleAlongCurve → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.SmoothNormPolynomialGrowth → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → OneBlockSectionInversionForm := by
  intro k1 k1b k1c _ k3 _ x
  set a := x.1.natAbs with ha
  set K := max a 1 + 2 with hK
  obtain ⟨A, r, h3⟩ := k3 ℝ 2 (pr x) 0 K
  have nr := GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula.nr_self 2 (pr x)
  refine ⟨K, ((K : ℝ) + 1) * (A * (((2 : ℕ) : ℝ) * 1) ^ r), fun f hf B hB o ho => ?_⟩
  set M := A * (((2 : ℕ) : ℝ) * 1) ^ r * B with hMd
  have hM : ∀ g : GL (Fin 2) ℝ, HasEntriesBoundedBy (((2 : ℕ) : ℝ) * 1) g → PBk K (fun x => f (x * g)) M :=
    fun g hg => (h3 _ nr f hf).2 B g _ (by norm_num) hg hB
  set X1 := o⁻¹.val * single 0 1 1 * o.val with hX1
  set X2 := o⁻¹.val * single 1 0 1 * o.val with hX2
  set c : ℂ := (-1) ^ (a + 1) with hc
  have nc : ‖c‖ = 1 := by simp [hc]
  let φ : ℕ → ℝ → ℂ := fun k y => ((li X1)^[k] f) (wl 2 * nu y * o)
  let ψ : ℕ → ℝ → ℂ := fun k y => c * ((li X2)^[k] f) (1 * nl y * o)
  have hφ : ∀ k y, HasDerivAt (φ k) (φ (k + 1) y) y := fun k y => by
    have := der k1c (smooth_iterate_lieDeriv k1 hf.1 X1 k) _ (sq0 h01) (wl 2) o y
    simp only [φ, Function.iterate_succ_apply']; exact this
  have hψ : ∀ k y, HasDerivAt (ψ k) (ψ (k + 1) y) y := fun k y => by
    have := (der k1c (smooth_iterate_lieDeriv k1 hf.1 X2 k) _ (sq0 h10) 1 o y).const_mul c
    simp only [ψ, Function.iterate_succ_apply']; exact this
  have bφ : ∀ k ≤ K, ∀ y : ℝ, |y| ≤ 1 → ‖φ k y‖ ≤ M := fun k hk y hy => bd k1 k1b hf.1 hM h01 o (wl 2) ho unitary_longElement_two y hy k hk
  have bψ : ∀ k ≤ K, ∀ y : ℝ, |y| ≤ 1 → ‖ψ k y‖ ≤ M := fun k hk y hy => by
    simp only [ψ]; rw [norm_mul, nc, one_mul]
    exact bd k1 k1b hf.1 hM h10 o 1 ho unitary_one_real y hy k hk
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bφ 0 (Nat.zero_le _) 0 (by simp))
  have hAB : ((K : ℝ) + 1) * (A * (((2 : ℕ) : ℝ) * 1) ^ r) * B = ((K : ℝ) + 1) * M := by rw [hMd]; ring
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hle : M ≤ ((K : ℝ) + 1) * M := by nlinarith
  simp only [nN_eq]
  rw [hAB]
  have sh := shape x hf o
  rw [← ha, ← hc] at sh
  by_cases h0 : a = 0
  · refine ⟨fun y : ℝ => (y : ℂ) * ψ 0 y, cd φ hφ, contDiff_id_mul_psi ψ hψ, fun y hy => ?_, fun j hj y hy => ⟨?_, ?_⟩⟩
    · have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy; linarith
      rw [sh y hy0, h0]
      simp only [ψ, Function.iterate_zero, id]
      simp
      ring
    · have := iteratedDeriv_zeroth_eq φ hφ j
      rw [show (fun y : ℝ => f (wl 2 * nu y * o)) = φ 0 from rfl, this]
      exact (bφ j hj y hy).trans hle
    · cases j with
      | zero =>
        rw [iteratedDeriv_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := bψ 0 (Nat.zero_le _) y hy
        nlinarith [abs_nonneg y, norm_nonneg (ψ 0 y)]
      | succ j =>
        rw [iteratedDeriv_succ_id_mul_psi ψ hψ j]
        have b1 := bψ (j + 1) hj y hy
        have b2 := bψ j (by omega) y hy
        have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        have nj : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
          rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        calc ‖(y : ℂ) * ψ (j + 1) y + ((j : ℂ) + 1) * ψ j y‖ ≤ |y| * ‖ψ (j + 1) y‖ + ((j : ℝ) + 1) * ‖ψ j y‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul (y : ℂ), norm_mul ((j : ℂ) + 1), Complex.norm_real, Real.norm_eq_abs, nj]
          _ ≤ 1 * M + (K : ℝ) * M := add_le_add (mul_le_mul hy b1 (norm_nonneg _) zero_le_one) (mul_le_mul hjK b2 (norm_nonneg _) hK0)
          _ = _ := by ring
  · refine ⟨ψ 0, cd φ hφ, cd ψ hψ, fun y hy => ?_, fun j hj y hy => ⟨?_, ?_⟩⟩
    · have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy; linarith
      rw [sh y hy0]
      have e : ((a : ℤ) - 1) = ((max a 1 - 1 : ℕ) : ℤ) := by
        have : max a 1 = a := max_eq_left (by omega)
        rw [this]; omega
      rw [e, zpow_natCast]
      simp only [ψ, Function.iterate_zero, id]
      ring
    · have := iteratedDeriv_zeroth_eq φ hφ j
      rw [show (fun y : ℝ => f (wl 2 * nu y * o)) = φ 0 from rfl, this]
      exact (bφ j hj y hy).trans hle
    · rw [iteratedDeriv_zeroth_eq ψ hψ j]
      exact (bψ j hj y hy).trans hle

end GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
