import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.VanishingAverages

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WeightedL1Norm

theorem main : AdelicBasicFactsHold → SmoothVectors₃.SiegelSetReduction → ConverseTheoremPreliminaries.SimpleTypeAutomorphicCuspidal → EigenvectorFromZeros.St_dif → St_decay := by
  intro K hsie hcu hdif k _ _ _ _ m S u₀ u₁ δ ϖ₀ M F hm hD g₀ hg₀ ν b
  obtain ⟨r, hMG, hSm⟩ := hD.mg
  obtain ⟨K₀, c, hK₀, hsg⟩ := hsie k m
  have hΩ : IsCompact ((fun ω : G k m => uh ω * g₀) '' K₀) := hK₀.image (continuous_adelicBlockEmbed.mul continuous_const)
  have d0 : 0 < Module.finrank ℚ k := Module.finrank_pos
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Module.finrank ℚ k * m ^ 2 * (r + ν * m) := ⟨_, rfl⟩
  obtain ⟨C, C0, hC⟩ := core K.cmp K.bas K.sa K.avg K.ht hdif F r M hMG hSm hD.lev hD.inv _ hΩ
    N
  obtain ⟨L, hL⟩ := hK₀.exists_bound_of_continuousOn (continuous_logDet₃ (k := k) (m := m) K.ln).continuousOn
  obtain ⟨n₁, hn₁⟩ := hK₀.exists_bound_of_continuousOn (f := fun ω : G k m => nm (glInfiniteComponent (uh ω)))
    (matrixSize_continuous.comp ((K.cmp k (m + 1)).cont.1.comp continuous_adelicBlockEmbed)).continuousOn
  obtain ⟨H₁, hH₁⟩ := hK₀.exists_bound_of_continuousOn (f := fun ω : G k m => hh (uh ω))
    ((K.ht k (m + 1)).cont.comp continuous_adelicBlockEmbed).continuousOn
  refine ⟨C * (n₁ * nm (glInfiniteComponent g₀)) ^ (2 * N) * (3 * H₁ * 2 * hh g₀) ^ r *
    Real.exp ((r + ν * m) * (|b + L| + 3 * (m : ℝ) ^ 2 * max c 0) + ν * L), 2 * N + r,
    fun y h hb => ?_⟩
  obtain ⟨γ, x, hx, hω⟩ := hsg h
  set T : G k m := dg fun i => zr k (x i) with hT
  set ω := T⁻¹ * (rat γ * h) with hωd
  have e1 : rat γ * h = T * ω := by rw [hωd, mul_inv_cancel_left]
  have eF : F (uh h * (jE y * g₀)) = F (uh (T * ω) * (jE y * g₀)) := by
    rw [← e1, map_mul, adelicBlockEmbed_rational, mul_assoc]; exact (apply_rat_mul hD _ _).symm
  have elnd : lnd h = ∑ i, x i + lnd ω := by
    have := logDet_mul₄ K.ln (rat γ) h
    rw [e1, logDet_mul₄ K.ln, GeneralLinearForms.Proofs₂.BandIdentityComparison.logDet_rational K.ln, hT, logNormDet_diagonal_realIdele K.mat K.ln] at this
    linarith
  have hLω := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hL ω hω))
  obtain ⟨D, halt, hA⟩ := comb m hm (max c 0) (b + L) (le_max_right _ _) x
    (fun i j hij => (hx i j hij).trans (by gcongr; exact le_max_left _ _)) (by linarith [hLω.1])
  set A₀ : ℝ := |b + L| + 3 * (m : ℝ) ^ 2 * max c 0 with hA₀
  have A0 : 0 ≤ A₀ + (m : ℝ) ^ 2 * D := (abs_nonneg _).trans (hA ⟨0, by omega⟩)
  set g₁ := uh (T * ω) * (jE y * g₀) with hg₁
  set B := glInfiniteComponent (uh ω) * y * glInfiniteComponent g₀ with hB
  have hv : ∀ v, gv v g₁ = gv v (uh ω * g₀) := fun v => by
    rw [hg₁, map_mul uh, hT, uh_diagonal_zr_eq_diagonal_zr_ext K.mat K.ln]
    simp only [map_mul, localComponent_diagonal_zr_eq_one K.mat K.ln, ((K.cmp k (m + 1)).jE _).2 v, one_mul]
  have hi : glInfiniteComponent g₁ = (dg fun i => Units.map (pinf (k := k)).toMonoidHom (zr k (ext x i))) * B := by
    rw [hg₁, map_mul uh, hT, uh_diagonal_zr_eq_diagonal_zr_ext K.mat K.ln, hB]
    simp only [map_mul, archComponent_diagonal_zr K.mat, ((K.cmp k (m + 1)).jE _).1, mul_assoc]
  have hofs : Ofs S (jE y * g₀) := fun u hu => by rw [map_mul, ((K.cmp k (m + 1)).jE _).2 u, one_mul, hg₀ u hu]
  have key : ‖F g₁‖ ≤ C * (‖B.inv‖ * Real.exp (-D / (Module.finrank ℚ k : ℕ)) * ‖B.val‖) ^ N *
      hh g₁ ^ r := by
    rcases halt with ⟨i, i0, im, hi'⟩ | hrow
    · refine hC (Blk m i) (posB m i) g₁ _ B _ (fun a => ext x a / (Module.finrank ℚ k : ℕ)) _ ⟨ω, hω, rfl⟩ hv hi
        (fun a => ((K.ln k).zr _).2.1) (Real.exp_pos _).le (fun q => ?_) (van_blk K.mat K.cmp hcu hD _ hofs i i0 im _)
      apply Real.exp_le_exp.2
      show ext x q.1.2.castSucc / _ - ext x q.1.1.castSucc / _ ≤ _
      rw [ext_cs, ext_cs, ← sub_div]
      exact div_le_div_of_nonneg_right (hi' _ _ q.2.1 q.2.2) (Nat.cast_nonneg _)
    · refine hC (Fin m) (posR m) g₁ _ B _ (fun a => ext x a / (Module.finrank ℚ k : ℕ)) _ ⟨ω, hω, rfl⟩ hv hi
        (fun a => ((K.ln k).zr _).2.1) (Real.exp_pos _).le (fun q => ?_) (van_row hD _ ⟨gv u₁ ω, ?_⟩)
      · apply Real.exp_le_exp.2
        show ext x q.castSucc / _ - ext x (Fin.last m) / _ ≤ _
        rw [ext_cs, ext_last, zero_div, sub_zero]
        exact div_le_div_of_nonneg_right (hrow q) (Nat.cast_nonneg _)
      · rw [hv, map_mul, hg₀ u₁ hD.u1, mul_one, localComponent_adelicBlockEmbed₂]
  rw [eF]
  have hnB : nm B ≤ n₁ * nm (glInfiniteComponent g₀) * nm y := by
    have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hn₁ ω hω))
    calc nm B ≤ nm (glInfiniteComponent (uh ω) * y) * nm (glInfiniteComponent g₀) := matrixSize_mul_le₂ _ _
      _ ≤ nm (glInfiniteComponent (uh ω)) * nm y * nm (glInfiniteComponent g₀) := by gcongr; exacts [zero_le_matrixSize _, matrixSize_mul_le₂ _ _]
      _ ≤ n₁ * nm y * nm (glInfiniteComponent g₀) := by gcongr; exacts [zero_le_matrixSize _, zero_le_matrixSize _]
      _ = _ := by ring
  have ht := K.ht k (m + 1)
  have hp : ∀ g : G k (m + 1), 0 ≤ hh g := fun g => zero_le_one.trans (ht.one g).1
  refine fin_ineq ‖F g₁‖ C ‖B.inv‖ ‖B.val‖ (n₁ * nm (glInfiniteComponent g₀)) (nm y) D (A₀ + (m : ℝ) ^ 2 * D) A₀ L (lnd h) (hh g₁) (3 * H₁ * 2 * hh g₀) (Module.finrank ℚ k) m r ν N d0 C0 (norm_nonneg _) (norm_nonneg _)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hnB) ((le_add_of_nonneg_right (norm_nonneg _)).trans hnB) (hp _) ?_ rfl hN ?_ key
  · have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hH₁ ω hω))
    have h2 : hh (uh T) ≤ 3 * Real.exp (A₀ + (m : ℝ) ^ 2 * D) := by
      rw [hT, uh_diagonal_zr_eq_diagonal_zr_ext K.mat K.ln]
      exact ht.zr _ _ A0 (ext_abs x _ A0 hA)
    have h3 : hh (jE y : G k (m + 1)) ≤ 2 * nm y := by
      rw [ht.jE]; linarith [GeneralLinearForms.Proofs₂.ArchimedeanNormLowerBound.one_le_matrixNorm y]
    calc hh g₁ ≤ hh (uh T) * (hh (uh ω) * (hh (jE y : G k (m + 1)) * hh g₀)) := by
          rw [hg₁, map_mul, mul_assoc]
          refine ((ht.one _).2.2.2 _).trans (mul_le_mul_of_nonneg_left ?_ (hp _))
          refine ((ht.one _).2.2.2 _).trans (mul_le_mul_of_nonneg_left ?_ (hp _))
          exact (ht.one _).2.2.2 _
      _ ≤ (3 * Real.exp (A₀ + (m : ℝ) ^ 2 * D)) * (H₁ * ((2 * nm y) * hh g₀)) := by
          exact mul_le_mul h2 (mul_le_mul h1 (mul_le_mul_of_nonneg_right h3 (hp _)) (mul_nonneg (hp _) (hp _)) ((hp (uh ω)).trans h1))
            (mul_nonneg (hp _) (mul_nonneg (hp _) (hp _))) (by positivity)
      _ = _ := by ring
  · have : ∑ _i : Fin m, -(A₀ + (m : ℝ) ^ 2 * D) ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => (abs_le.1 (hA i)).1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [elnd]; linarith [hLω.1]

end GeneralLinearForms.Proofs₂.EigenvectorDecay
