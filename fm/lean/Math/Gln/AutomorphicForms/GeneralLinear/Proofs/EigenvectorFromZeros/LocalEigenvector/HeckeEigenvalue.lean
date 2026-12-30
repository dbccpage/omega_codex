import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.HeckeOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

theorem alg (s α : ℂ) (Q : ℂ) (hs : s ≠ 0) (hQ : s ^ 2 = Q) (a j : ℕ) : Q ^ (j * a) * (α / s ^ a) ^ j = (s ^ a * α) ^ j := by
  rw [← hQ, div_pow, mul_pow]
  field_simp
  ring

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → LocalIwasawaMirabolicDecomposition → HeckeSumOnWhittakerFunction → St_uniq → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceCosetSumEigenvalue := by
  intro K hC hw hE hu hL k _ _ _ _ m S v ϖ M c α Φ W hK1 j R hR g
  have hm := K.mat
  have h2 : ∀ x₀ ∈ R, x₀ ∈ IntegralLastRowDeterminantSet v M j := fun x hx => (hR.2.1 x hx).1
  have hZP : ∀ x₀ ∈ R, HasLastRowZeroOffDiagonal x₀ := fun x hx => by
    obtain ⟨b, n, ν, -, -, -, -, rfl, -⟩ := (hR.2.1 x hx).2
    exact centreMirabolic_column_mul_blockEmbed hm _ _
  set Λ : ℂ := (√(q v) ^ (m + 1) * α) ^ j with hΛ
  have hk1 := fun {κ} (hκ : K1 v M κ) g => T_k1 K.bas K.cmp hR.1 h2 Λ hK1 hκ g
  have hc := T_cont R Λ W.cont
  have hi := T_inv R Λ W.inv
  have hq := (K.q1 k).1 v
  have hs0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by linarith)).ne'
  have h0 : ∀ y ∈ CentreMirabolicLocus S, gv v y = 1 → ∀ l, co c 0 (T R Λ Φ) (y * pw v ϖ l) = 0 := by
    intro y hy hy1 l
    by_cases hA : Antitone l
    swap
    · have := (hE k (m + 1) v ϖ c (T R Λ Φ) y W.unif W.un hc hi
        (fun κ hκ g => by rw [adelicBlockEmbed_localEmbed K.cmp]; exact hk1 (k1_up hm M hκ) g) hy1).1 l hA
      unfold EigenvectorFromZeros.sq at this
      exact (mul_eq_zero.1 this).resolve_right (zpow_ne_zero _ hs0)
    by_cases hn : l (Fin.last m) < 0
    · exact neg K hC W.unif W.un hc hi (fun b hb g => hk1 (k1_col K.bas hm M hb) g) hy1 l hn
    have hl0 : 0 ≤ l := fun i => (not_lt.1 hn).trans (hA (Fin.le_last i))
    rw [← act_mu, hL k _ c 0 _ Φ W.cont, act_mu]
    unfold T
    have ht : ∀ x₀ ∈ R, co c 0 Φ (y * pw v ϖ l * finitePlaceEmbedding v x₀) =
        if ‖x₀.val 0 0‖ = (q v ^ j)⁻¹ then (α / √(q v) ^ (m + 1)) ^ j * (firstCoordPowerSequence (α / √(q v) ^ (m + 1)) l * co c 0 Φ y) else 0 := by
      intro x hx
      obtain ⟨b, n, ν, hb, hn, hν, hs, rfl, hk⟩ := (hR.2.1 x hx).2
      rw [term K hC W.unif W.un W.cont W.inv _ hy1 (W.h3 y hy hy1) l hA hl0 j b n ν hb hn hν hs hk, x00 hm b hn]
      simp only [norm_uniformiser_zpow_eq_iff K.bas K.q1 W.unif]
    rw [Finset.sum_congr rfl ht, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, W.h3 y hy hy1 l]
    have hcard : (((R.filter fun x₀ => ‖x₀.val 0 0‖ = (q v ^ j)⁻¹).card : ℕ) : ℂ) = ((q v : ℝ) : ℂ) ^ (j * (m + 1)) := by
      rw [← Complex.ofReal_pow, ← hR.2.2, Complex.ofReal_natCast]
    rw [hcard, ← mul_assoc, alg _ α _ hs0 (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]), sub_self]
  have hT : T R Λ Φ = 0 := hu k (m + 1) S M c _ W.un.1 W.md hc hi (T_lev K.bas K.cmp hR.1 h2 Λ hK1 W.lev)
    (zeroCoeff_vanishing_heckeOperator K hC hL hZP Λ W.cont W.inv W.z00)
    (red K hC hw hL W.unif W.mem hc hi (fun κ hκ g => hk1 (k1_up hm M hκ) g)
      (fun z => by obtain ⟨w, h⟩ := W.cen z; exact ⟨w, T_cen K.cmp hZP Λ z w h⟩) h0)
  have := congrFun hT g
  unfold T at this
  exact sub_eq_zero.1 this

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
