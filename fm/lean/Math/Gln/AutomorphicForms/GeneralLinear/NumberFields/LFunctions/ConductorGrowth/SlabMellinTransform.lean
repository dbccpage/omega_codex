import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.SlabEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem slabMellinBound_of_decay (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_decay k → SlabMellinBound k := by
  intro hd m n h N η M φ' R h0 hN hη hc hcu hsm hlev
  have hl := adelic_analysis_logarithm_statement k
  have ho := (reduction_theory_aux_two k n).lnd
  have hc' : ∀ z g, ‖φ' (blockScalarDiagonal n z * g)‖ = ‖φ' g‖ := fun z g => by rw [hc, norm_mul, hη.abs, one_mul]
  have hD := s_UniformDecay_St_deU k n Unit (fun _ => φ') M h0 (fun _ => ⟨hcu, hsm, hlev⟩) fun j => ⟨_, fun _ => ⟨le_max_left _ _, le_max_right _ _⟩⟩
  obtain ⟨N', hN', hd⟩ := hd m n h N h0 hN
  obtain ⟨Nd, Cd, hdu⟩ := s_RankinSelbergIntegrals_St_dual k n h0
  obtain ⟨i, hi⟩ := exists_nat_ge (|R| + 1)
  obtain ⟨j, K, K0, hK⟩ := exists_enorm_mul_th_le_exp_lnd φ' hc' hD N' i Nd
  obtain ⟨r, C, hd⟩ := hd j
  obtain ⟨V, V0, hV⟩ := exists_slab_volume_le (k := k) h0
  obtain ⟨L, hL1, hL⟩ := (s_Rw_St_co1 k (m + 1) 1).clm n
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = |C| * (K * Real.exp i) * (|Cd| * Real.exp (-(Cd * ln N'))) := ⟨_, rfl⟩
  have c0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  refine ⟨r, 2 * (c₁ + ‖φ'‖ * V), fun t A φ hφ hA => ?_⟩
  have hφA : ‖φ‖ ≤ A := hA [] (by simp) (by simp)
  have A0 : 0 ≤ A := (norm_nonneg _).trans hφA
  obtain ⟨F, hF⟩ : ∃ F : G k n → ℂ, F = fun g => co 1 n φ (up (h.trans m.le_succ) g) * φ' g := ⟨_, rfl⟩
  have e : ∀ s g, ig (h.trans m.le_succ) n φ φ' s g = F g * exp (s * lnd g) := fun s g => by
    rw [ig, (s_Rw_St_co1 k n (-1)).top n _ n.le_succ, hF]
  have mF : Measurable F := by
    rw [hF, ← hL]
    exact (((L φ).continuous.comp (Proofs₂.LastRowFamilies.cont_up _)).mul φ'.continuous).measurable
  have iF : IsInvariantRationalUnipotentFromRow n fun g => ‖F g‖ₑ := fun γ g hγ => by
    have e1 : up (h.trans m.le_succ) (rat γ : G k n) = rat (up (h.trans m.le_succ) γ) := (((reductionTheory_matrix_holds k (m + 1)).map _ _).2.1 n _ γ).symm
    simp only [hF, map_mul, e1, hcu.1 γ g hγ]
    rw [(s_Rw_St_co2 k (m + 1) 1 φ hφ.1.1 n).1 _ _ ((((reductionTheory_matrix_holds k (m + 1)).up n _ γ).2.1 n le_rfl).2 hγ)]
  obtain ⟨T, hT⟩ : ∃ T, lnd (blockScalarDiagonal n t : G k n) = -T := ⟨_, (neg_neg _).symm⟩
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ i → ∀ x : ℝ, x + 1 ≤ 0 → ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂qm k n n ≤
      .ofReal ((c₁ + ‖φ'‖ * V) * A * Real.exp (a * T) * Real.exp (a * x)) := by
    intro a a0 ai x hx
    rw [mul_assoc, ← Real.exp_add, ← mul_add, add_comm T]
    rcases le_total 0 (x + T) with hy | hy
    · calc _ ≤ ∫⁻ _ in {g | lnd g ∈ Set.Icc x (x + 1)}, .ofReal (A * ‖φ'‖) * 1 ∂qm k n n := by
            refine lintegral_mono fun g => ?_
            rw [mul_one, ← ofReal_norm, hF, ← hL]
            refine ENNReal.ofReal_le_ofReal ((norm_mul_le _ _).trans (mul_le_mul (((L φ).norm_coe_le_norm _).trans ?_) (φ'.norm_coe_le_norm _) (norm_nonneg _) A0))
            exact (L.le_opNorm φ).trans ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans hφA)
        _ ≤ .ofReal (A * ‖φ'‖) * .ofReal V := by rw [lintegral_const_mul _ measurable_const]; gcongr; exact hV x
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
          nlinarith [mul_nonneg c0 A0]
    · have e1 := lintegral_slab_translate _ mF.enorm iF (blockScalarDiagonal n t) (x + T)
      rw [hT, add_neg_cancel_right] at e1
      rw [e1]
      calc _ ≤ ∫⁻ g in {g | lnd g ∈ Set.Icc (x + T) (x + T + 1)}, .ofReal (|C| * A * (K * Real.exp (i * (x + T + 1)))) * th Nd N' g ∂qm k n n := by
            refine setLIntegral_mono' (measurableSet_slab₂ _) fun g hg => ?_
            have h1 := hd t A φ hφ hA (g * blockScalarDiagonal n t)
            have h2 : ‖φ' (g * blockScalarDiagonal n t)‖ₑ = ‖φ' g‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, ← Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, hc']
            have h3 : C * A * Real.exp ((m - n) * lnd (g * blockScalarDiagonal n t)) ≤ |C| * A := by
              refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) A0) (Real.exp_pos _).le).trans
                (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (by exact_mod_cast h)) ?_)))
              rw [ho.2.1, hT]; linarith [hg.2]
            rw [mul_inv_cancel_right] at h1
            simp only [hF, enorm_mul, h2]
            calc _ ≤ .ofReal (|C| * A) * th j N' g * ‖φ' g‖ₑ := by gcongr; exact h1.trans (by gcongr)
              _ ≤ .ofReal (|C| * A) * (.ofReal (K * Real.exp (i * (x + T + 1))) * th Nd N' g) := by
                rw [mul_assoc, mul_comm (th j N' g)]
                refine mul_le_mul' le_rfl ((hK g).trans ?_)
                gcongr
                exact hg.2
              _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ .ofReal (|C| * A * (K * Real.exp (i * (x + T + 1)))) * .ofReal (Cd * Real.exp (x + T - Cd * ln N')) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact hdu N' _ hN' hy
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ |C| * A * (K * Real.exp (i + a * (x + T))) * (|Cd| * Real.exp (-(Cd * ln N'))) := by
                refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self Cd) (Real.exp_pos _).le) (by positivity)) ?_
                gcongr
                · nlinarith
                · linarith
            _ = c₁ * A * Real.exp (a * (x + T)) := by rw [hc₁, Real.exp_add]; ring
            _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  simp only [e]
  refine ⟨(slab_mellin_transform_bound F mF |R| _ (abs_nonneg _) (by positivity) (key _ (abs_nonneg _) (by linarith))).1.mono fun s hs => ?_, fun s hs => ?_⟩
  · exact lt_of_le_of_lt (neg_le_neg (le_abs_self R)) hs
  · refine ((slab_mellin_transform_bound F mF (|s.re| + 1) _ (by positivity) (by positivity) (key _ (by positivity) (by linarith [le_abs_self R]))).2 s
      (by linarith [neg_abs_le s.re])).trans (le_of_eq ?_)
    rw [Proofs₂.TestFunctionDecay.logNormDet_scalar₃ hl (reductionTheory_matrix_holds _ n)] at hT
    rw [← Real.exp_mul, show -ln t * (n * (|s.re| + 1)) = (|s.re| + 1) * T by linear_combination (-(|s.re| + 1)) * hT]
    ring

end GeneralLinearForms.Growth
