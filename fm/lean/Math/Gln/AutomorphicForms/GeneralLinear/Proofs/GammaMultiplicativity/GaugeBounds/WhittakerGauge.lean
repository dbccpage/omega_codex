import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaugeBounds.UnipotentEntryBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaugeEstimate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GodementJacquet.AdelicHeight

open GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WhittakerSupportGauge

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.FourierCoefficientSlowlyIncreasing → EisensteinSums.ArchimedeanKernelConvolution → DiagonalElementHeightBound → SmoothedWhittakerTranslatesGauge := by
  intro hb _ hcm hp hd _ hm h1 hht₀ hC hM hE hht k _ _ _ m r c ν _ κ F M₁ c0 hκ hF iF lF y hy
  have A := hb k
  have hc := hcm k (m + 1)
  have M := hm (Ad k) (m + 1)
  have M' := hm (Ad k) m
  have ht := hht₀ k (m + 1)
  obtain ⟨K₀, K₁, hE'⟩ := hE k (m + 1) r ν κ (Nat.succ_pos m) hκ
  obtain ⟨CF, hCF⟩ := hF.2
  obtain ⟨cΦ, -, -, iΦ, lΦ, -, -, fΦ⟩ := hE' F CF hF.1 hCF
  replace iΦ := iΦ _ iF
  replace lΦ := lΦ _ lF
  obtain ⟨⟨cV, C₁, hV⟩, -⟩ := hM k (m + 1) r c F 0 hF
  have hD := diff hc ht hκ cV hV (co c 0 (cvE ν κ F)) (fun g => fΦ c 0 g)
  have hN := fun y g hy => co_ne hC M c cΦ iΦ y g hy
  obtain ⟨e, e', hh'⟩ := hht k (m + 1)
  obtain ⟨M₀, iM, hs⟩ := exists_denominator_roots_of_whittaker_ne_zero A hc hp hd hC M M' c0 (h1 k (m + 1) c) cΦ iΦ lΦ y
  obtain ⟨Ch, hCh⟩ := hh' M₀
  refine ⟨continuous_translatedWhittakerRestriction hC c cΦ iΦ y, (e' * r : ℝ), fun C₀ N => ?_⟩
  obtain ⟨B, B0, hB⟩ := decay A hc hp M ht c0 hN hD (|C₀| + 1) ((N + e * r) * m)
  have p : ∀ g : G k (m + 1), 0 ≤ hh g := fun g => zero_le_one.trans (ht.one g).1
  have py := p y
  set c₂ : ℝ := (1 + ‖pinf ((1 : (Ad k)ˣ)).val‖) ^ e * Real.exp (-e' * ln (1 : (Ad k)ˣ)) with hc2
  have c20 : 0 ≤ c₂ := by positivity
  set b₁ : ℝ := 1 + 2 * (((m + 1 : ℕ) : ℝ) * (|C₀| + 1)) with hb1
  have b10 : 0 ≤ b₁ := by positivity
  refine ⟨M₀, B * (|Ch| * c₂ * (b₁ * hh y)) ^ r, fun u t o hu ho => ?_⟩
  beta_reduce
  have G0 : 0 ≤ ∏ i, gz N M₀ (rt t i).val * Real.exp (-(e' * r : ℝ) * ln (rt t i)) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (decayFunction_nonneg _ _ _) (Real.exp_pos _).le
  by_cases ne : TranslatedWhittakerRestriction c (cvE ν κ F) y (u * dg t * o) = 0
  · rw [show co c 0 (cvE ν κ F) (up m.le_succ (u * dg t * o) * y) = 0 from ne, norm_zero]
    exact mul_nonneg (by positivity) G0
  have io := io_of_mem_Om ho
  have I := hs u o t hu io ne
  have pb := norm_archComponent_uh_entries_le (hm (EE k) (m + 1)) ho
  have pb' : ∀ a b, ‖(glInfiniteComponent (uh o * y)).val a b‖ ≤ |C₀| + 1 ∧ ‖(glInfiniteComponent (uh o * y)).inv a b‖ ≤ |C₀| + 1 := by
    rw [map_mul, hy, mul_one]; exact pb
  have eq : ‖co c 0 (cvE ν κ F) (up m.le_succ (u * dg t * o) * y)‖ = ‖co c 0 (cvE ν κ F) (dg (ex1 t) * (uh o * y))‖ := by
    rw [map_mul, map_mul, mul_assoc, mul_assoc, hN _ _ (unipotent_adelicBlockEmbed M M' hu), norm_mul, (hp k).2.1, one_mul, blockEmbed_succ_diagonal_eq_extension M t]
  obtain ⟨d0, d1⟩ := hB (ex1 t) (uh o * y) pb'
  rw [eq]
  have H := hCh (ex1 t) (Fin.lastCases (by rw [root_extendByOne_last]; simpa using iM) (fun i => by rw [rt_ex1_castSucc]; exact I i))
  rw [Fin.prod_univ_castSucc] at H
  simp only [rt_ex1_castSucc, root_extendByOne_last] at H
  have P0 : 0 ≤ ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i))) := Finset.prod_nonneg fun i _ => by positivity
  have Hg : hh (dg (ex1 t) * (uh o * y)) ≤ |Ch| * c₂ * (b₁ * hh y) * ∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i))) :=
    calc _ ≤ hh (dg (ex1 t) : G k (m + 1)) * (hh (uh o) * hh y) :=
          ((ht.one _).2.2.2 _).trans (mul_le_mul_of_nonneg_left ((ht.one _).2.2.2 _) (p _))
      _ ≤ (|Ch| * ((∏ i, ((1 + ‖pinf (rt t i).val‖) ^ e * Real.exp (-e' * ln (rt t i)))) * c₂)) * (b₁ * hh y) :=
          mul_le_mul (H.trans (mul_le_mul_of_nonneg_right (le_abs_self Ch) (mul_nonneg P0 c20)))
            (mul_le_mul_of_nonneg_right (height_le_of_entry_bound hc (by positivity) (io_uh_of_io M io) pb) py) (mul_nonneg (p _) py) (by positivity)
      _ = _ := by ring
  have S := prodb (fun i => ‖pinf (rt t i).val‖) (N + e * r) (norm_nonneg _) (fun i => norm_nonneg _) d0 fun i => by
    have := d1 i.castSucc (by simp)
    rwa [rt_ex1_castSucc] at this
  have T := fin2 (e := e) (r := r) (N := N) (e' := e') (B := B * (|Ch| * c₂ * (b₁ * hh y)) ^ r) (fun i => ‖pinf (rt t i).val‖) (fun i => ln (rt t i))
    (fun i => norm_nonneg _) (S.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p _) Hg r) B0).trans_eq (by rw [mul_pow, ← mul_assoc])))
  refine T.trans_eq ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [gz, if_pos (I i)]

end GeneralLinearForms.Proofs₂.GaugeEstimate
