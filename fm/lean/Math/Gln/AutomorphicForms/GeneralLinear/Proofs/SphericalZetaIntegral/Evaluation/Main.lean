import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.Evaluation.CosetRepresentatives

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SphericalZetaIntegral GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → GodementJacquet.St_lcF2 → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.FinitePlaceAdelicEmbedding → CompleteSymmetricPowerSeries → TamagawaSumSpherical → SphericalGodementJacquetIntegral := by
  intro hk hlc hzi _ hsn tam k _ _ N v ϖ μ _ r φ β hN hϖ hmg hsat h0
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hb := hk.bas k
  have := ultra hb v
  have hq : 2 ≤ q v := (hk.q1 k).1 v
  have : ProperSpace (v.adicCompletion k) := GeneralLinearForms.Proofs₂.SphericalMeasureScaling.proper hb v (by linarith)
  have hL := hlc k v μ inferInstance
  have hlin := ((GeneralLinearForms.GodementJacquet.LocalFieldLinearChange.main _ μ _ _ hL).2 (m + 1) (m + 1)).2.2.1
  obtain ⟨hmeas, σ₀, hσ⟩ := hzi _ μ _ _ hL (m + 1) r
  obtain ⟨C₀, -, hC₀⟩ := hsn (m + 1) 1 β hsat.1
  obtain ⟨C, hC⟩ := hmg.2
  have hS := Sfin hb v (by linarith) μ hlin
  have ht := hk.ht k (m + 1)
  have cj := GeneralLinearForms.Proofs₂.SphericalFunctionSplitting.cj (n := m + 1) hb v
  refine ⟨(muM μ (m + 1) (m + 1)).real (LastRowLevelSet 1), max (σ₀ + ((m + 1 : ℕ) + 1) / 2) (Real.log (|C₀| + 1) / Real.log (q v)), vol_pos μ one_pos, ?_⟩
  intro s hs' g
  have hs1 := (le_max_left _ _).trans_lt hs'
  have hs2 := (le_max_right _ _).trans_lt hs'
  set f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ := fun x => φ (g * finitePlaceEmbedding v x) with hf
  have hf1 : f 1 = φ g := by rw [hf]; simp
  have hB : ∀ x, ‖f x‖ ≤ |C| * (hh g * 3) ^ r * sz x ^ r := fun x => by
    have a1 : hh (g * finitePlaceEmbedding v x) ≤ hh g * 3 * sz x := by
      refine ((ht.one g).2.2.2 _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ht.jF v x).trans (mul_le_mul_of_nonneg_left (GeneralLinearForms.Proofs₂.LocalEigenvectorTheorem.localMatrixSize_le_size v x) (by norm_num))) (zero_le_one.trans (ht.one g).1)
    have a0 : 0 ≤ hh (g * finitePlaceEmbedding v x) := zero_le_one.trans (ht.one _).1
    calc ‖φ (g * finitePlaceEmbedding v x)‖ ≤ C * hh (g * finitePlaceEmbedding v x) ^ r := hC _
      _ ≤ |C| * (hh g * 3 * sz x) ^ r := mul_le_mul (le_abs_self C) (pow_le_pow_left₀ a0 a1 r) (pow_nonneg a0 r) (abs_nonneg C)
      _ = |C| * (hh g * 3) ^ r * sz x ^ r := by rw [mul_pow, mul_assoc]
  have hint := hint_gen μ 1 r f (hmeas f (hmg.1.comp (continuous_const.mul cj))) _ hB (s - ((m + 1 : ℕ) + 1) / 2)
    (hσ _ (by simp at hs1 ⊢; linarith) _ (Psi_meas _) (Psi_dec _))
  have H := core μ (q v) 1 (by linarith) one_ne_zero hlin (fun j => (hS j).toFinset.image Quotient.out)
    (fun j x h1 h2 => reps hb v j (hS j) x h1 h2)
    (fun j x₀ h₀ => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h₀
      exact (mem_integralCosetsOfOrder_iff hb v j z).1 ((hS j).mem_toFinset.1 hz)) (hdet hb v) f
    (fun x κ h => by rw [hf]; simp only [map_mul, ← mul_assoc]; exact hsat.2.1 κ ((mem_maximalCompact_iff₇ hb v κ).2 h) _) _ hint
  have hSph : SpinorDefinitions.Sph ϖ β f := ⟨fun x hx y => by rw [hf]; simp only [map_mul, ← mul_assoc]; exact hsat.2.1 x hx _, fun i hi y => by
    have := hsat.2.2 ϖ hϖ i hi (g * finitePlaceEmbedding v y)
    unfold hecke at this
    simpa [hf, map_mul, mul_assoc] using this⟩
  have hsum : ∀ j : ℕ, ∑ x₀ ∈ (hS j).toFinset.image Quotient.out, f x₀ = ((√(q v) : ℝ) : ℂ) ^ (j * m) * hs (fun i => β.esymm i) (m + 1) j * f 1 := by
    intro j
    have h := tam k v (m + 1) ϖ β f hϖ hsat.1 (Multiset.prod_ne_zero h0) hSph j 1
    rw [Finset.sum_image (fun _ _ _ _ e => Quotient.out_injective e)]
    have h' : ∑ᶠ x ∈ IntegralCosetsOfOrder v m j, f (1 * x.out) = _ := h
    rw [finsum_mem_eq_finite_toFinset_sum _ (hS j)] at h'
    simp only [one_mul, hZ, hsat.1, Nat.cast_nonneg, if_true, Int.toNat_natCast, Nat.add_sub_cancel] at h'
    exact h'
  have Z : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => if ∀ a b, ‖x a b‖ ≤ 1 then 1 else 0) φ s g = ∫ x : Mx (m + 1) (v.adicCompletion k), ex0 f x * (if IsIntegralLastRowNear 1 x then 1 else 0) *
      cexp ((s - ((m + 1 : ℕ) + 1) / 2) * Real.log ‖(of x).det‖) ∂muM μ (m + 1) (m + 1) := by
    unfold LocalGodementJacquetZeta
    simp only [bounded_by_one_iff_norm_le_one]
    rfl
  rw [Z, ← hf1]
  refine fin_series β (m + 1) C₀ hC₀ (far (q v) (by linarith) C₀ s hs2) ?_
  convert H using 2 with j
  rw [← Finset.mul_sum, ← Finset.sum_mul, hsum j]
  exact term' (q v) (by linarith) m s _ _ _ j

end GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
