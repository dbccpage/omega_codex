import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.IntegrandTorusTranslate

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

theorem val {n : ℕ} (Q : ℝ) (hQ : 0 < Q) (s : (Fin n → ℤ) → ℂ) (σ : ℝ) (l : Fin n → ℤ) (j : ℕ) (h0 : 0 ≤ lastEntry l)
    (hs : ∑ i, l i = (j : ℤ)) :
    ‖((TorusRuleFactor Q s σ l).toReal : ℂ) * (Q : ℂ) ^ twoRhoPairing l‖ₑ = ENNReal.ofReal (‖s l‖ ^ 2 / Q ^ (σ * j)) := by
  have a1 : ‖((TorusRuleFactor Q s σ l).toReal : ℂ)‖ₑ = TorusRuleFactor Q s σ l := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (cl_top Q s σ l)]
  have a2 : ‖(Q : ℂ) ^ twoRhoPairing l‖ₑ = ENNReal.ofReal (Q ^ twoRhoPairing l) := by
    rw [← ofReal_norm, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hQ.le]
  rw [enorm_mul, a1, a2]
  unfold TorusRuleFactor
  rw [if_pos h0, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [norm_div, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs]
  have b1 : ((√Q) ^ twoRhoPairing l) ^ 2 = Q ^ twoRhoPairing l := by
    rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast, Real.sq_sqrt hQ.le]
  have b2 : Real.exp (σ * (-((j : ℤ) : ℝ) * Real.log Q)) = (Q ^ (σ * j))⁻¹ := by
    rw [Real.rpow_def_of_pos hQ, ← Real.exp_neg]; congr 1; push_cast; ring
  have b3 : Q ^ twoRhoPairing l ≠ 0 := zpow_ne_zero _ hQ.ne'
  rw [div_pow, b1, b2]
  field_simp

theorem pad_sum {n : ℕ} (hn : 0 < n) (j : ℕ) : ∑ i, pad n (fun _ : Fin 1 => j) i = (j : ℤ) := by
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [pad]
  · intro b _ hb
    have : ¬ b.val < 1 := fun e => hb (Fin.ext (by show b.val = 0; omega))
    simp [pad, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lst_pad_const_nonneg {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 ≤ lastEntry (pad n (fun _ : Fin 1 => j)) := by
  rw [last_eq_apply_pred hn]
  unfold pad
  split_ifs
  · exact Int.natCast_nonneg _
  · exact le_rfl

theorem pad_inj {n : ℕ} (hn : 0 < n) : Function.Injective fun j : ℕ => pad n (fun _ : Fin 1 => j) := by
  intro a b h
  have := congrFun h ⟨0, hn⟩
  simpa [pad] using this

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_mod → ReductionTheory.St_eu1 → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.St_fac → LocalFactorPieriBound := by
  intro hq1 hpl hbas hcmp hln hpsi hmat hom hmod heu1 hco1 hco2 hfac k _ _ _ n φ v a D t M F hn hQ hSat ha hD hB ht hM hW hF
  obtain ⟨ϖ, hU⟩ := (hpl k n v).1
  obtain ⟨s, hs⟩ := hfac k n 1 D v ϖ a hD hU ha
  have hb := hbas k
  have hc := hcmp k n
  have hl := hln k
  have hm := hmat (Ad k) n
  have hmv := hmat (v.adicCompletion k) n
  have ho := hom k n
  have h1 := hco1 k n 1
  have hp := (hpsi k).2.1
  have h2 := ((hco2 k n 1 φ hQ) 0).2.1
  have hq : 1 < q v := by linarith [(hq1 k).1 v]
  have hv : v ∉ ({v}ᶜ : Set (Pl k)) := by simp
  have P := (hs φ {v}ᶜ t 1 hQ hSat hv hB (by rw [map_one]; exact Subgroup.one_mem _)).1 (by rwa [mul_one])
  refine ⟨s, P.1, P.2, Real.exp ((∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i)) + 2 * |lnd (dg t : G k n)|), fun σ s1 s2 => ?_⟩
  have hFc : Continuous F := hF.sm.continuous
  have hmeas := measurable_translatedIntegrand hb ho h1 φ (dg t) M F hFc σ
  have hinv := translatedIntegrand_invariant hn hp hl hm ho φ h2 (dg t) (fun y hy => conj_diagonal_mem_zeroPattern hm t y hy) M F σ
  have Hn : ∀ g, ‖((hh φ (dg t) M F σ g).toReal : ℂ)‖ₑ = hh φ (dg t) M F σ g := fun g => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hh_ne_top _ _ _ _ _ _)]
  have Hinv : IsInvariantUnipotentTrivialColumns 0 fun g => ((hh φ (dg t) M F σ g).toReal : ℂ) := fun y g hy => by
    show ((hh φ (dg t) M F σ (y * g)).toReal : ℂ) = _
    rw [hinv y g hy]
  obtain ⟨-, heq, -⟩ := heu1 k n v ϖ (fun g => ((hh φ (dg t) M F σ g).toReal : ℂ)) (fun l => ((TorusRuleFactor (q v) s σ l).toReal : ℂ)) hU
    (Complex.measurable_ofReal.comp hmeas.ennreal_toReal) Hinv
    (fun g l hg => rule hmv hm hc _ Hinv _ _ (fun g hK => by
      show ((hh φ (dg t) M F σ (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g)).toReal : ℂ) = _
      rw [rule_e hb hm hc hl ho hn v hq ϖ hU M hM F φ (dg t) s σ l g hK ((hs φ {v}ᶜ t g hQ hSat hv hB hK).2 l),
        ENNReal.toReal_mul, Complex.ofReal_mul]) g hg)
  simp_rw [Hn] at heq
  have S1 := step1 hn hb hp hl hm ho h1 (hmod k n).1 φ h2 t ht M F hFc σ
  have S3 : ∑' j : ℕ, ENNReal.ofReal (‖s (pad n fun _ : Fin 1 => j)‖ ^ 2 / q v ^ (σ * j)) ≤
      ∑' l, ‖((TorusRuleFactor (q v) s σ l).toReal : ℂ) * (q v : ℂ) ^ twoRhoPairing l‖ₑ := by
    refine le_trans (le_of_eq (tsum_congr fun j => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective (pad_inj hn) fun l => ‖((TorusRuleFactor (q v) s σ l).toReal : ℂ) * (q v : ℂ) ^ twoRhoPairing l‖ₑ)
    exact (val (q v) (by linarith) s σ _ j (lst_pad_const_nonneg hn j) (pad_sum hn j)).symm
  have S2 : UnfoldedWhittakerSquareIntegral φ (dg t) M F Set.univ σ =
      (∑' l, ‖((TorusRuleFactor (q v) s σ l).toReal : ℂ) * (q v : ℂ) ^ twoRhoPairing l‖ₑ) * UnfoldedWhittakerSquareIntegral φ (dg t) M F {g | NK v g} σ := by
    rw [integral_eq_lintegral_integrand, integral_eq_lintegral_integrand, Measure.restrict_univ]; exact heq
  have hle : -(σ * lnd (dg t : G k n)) + ∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i) ≤
      (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i)) + 2 * |lnd (dg t : G k n)| := by
    have e1 : 0 ≤ σ * (lnd (dg t : G k n) + |lnd (dg t : G k n)|) :=
      mul_nonneg (by linarith) (by linarith [neg_abs_le (lnd (dg t : G k n))])
    have e2 : 0 ≤ (2 - σ) * |lnd (dg t : G k n)| := mul_nonneg (by linarith) (abs_nonneg _)
    nlinarith
  calc (∑' j : ℕ, ENNReal.ofReal (‖s (pad n fun _ : Fin 1 => j)‖ ^ 2 / q v ^ (σ * j))) * UnfoldedWhittakerSquareIntegral φ (dg t) M F {g | NK v g} σ
      ≤ (∑' l, ‖((TorusRuleFactor (q v) s σ l).toReal : ℂ) * (q v : ℂ) ^ twoRhoPairing l‖ₑ) * UnfoldedWhittakerSquareIntegral φ (dg t) M F {g | NK v g} σ := by gcongr
    _ = UnfoldedWhittakerSquareIntegral φ (dg t) M F Set.univ σ := S2.symm
    _ = ENNReal.ofReal (Real.exp (-(σ * lnd (dg t : G k n)))) *
          (ENNReal.ofReal (Real.exp (σ * lnd (dg t : G k n))) * UnfoldedWhittakerSquareIntegral φ (dg t) M F Set.univ σ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (Real.exp (-(σ * lnd (dg t : G k n)) + ∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (t i))) * UnfoldedWhittakerSquareIntegral φ 1 M F Set.univ σ := by
        rw [S1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    _ ≤ _ := by gcongr

end GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms
