import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCompactness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis NumberField.mixedEmbedding NumberField.InfinitePlace

variable {k : Type} [Field k] [NumberField k]

def BallNormBound (k : Type) [Field k] [NumberField k] (C : ℝ) : ℝ := ∏ w : InfinitePlace k, (max C 1) ^ (mult w)

theorem zero_lt_PB (C : ℝ) : 0 < BallNormBound k C :=
  Finset.prod_pos fun _ _ => pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _

theorem normAtPlace_le_norm_mixed (x : EE k) (w : InfinitePlace k) : normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ w)

theorem mixedEmbedding_norm_le_ballNormBound (C : ℝ) (x : EE k) (hx : ‖x‖ ≤ C) : mixedEmbedding.norm x ≤ BallNormBound k C := by
  rw [mixedEmbedding.norm_apply, BallNormBound]
  exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (normAtPlace_nonneg _ _) _)
    fun w _ => pow_le_pow_left₀ (normAtPlace_nonneg _ _) ((normAtPlace_le_norm_mixed x w).trans (hx.trans (le_max_left _ _))) _

theorem min_exp_div_PB_le_normAtPlace (C c : ℝ) (x : EE k) (hx : ‖x‖ ≤ C) (hN : Real.exp c ≤ mixedEmbedding.norm x) (w : InfinitePlace k) :
    min 1 (Real.exp c / BallNormBound k C) ≤ normAtPlace w x := by
  by_contra hlt
  push Not at hlt
  have hP := zero_lt_PB (k := k) C
  have h1 : normAtPlace w x < 1 := hlt.trans_le (min_le_left _ _)
  have h0 := normAtPlace_nonneg w x
  have hm : normAtPlace w x ^ mult w ≤ normAtPlace w x :=
    pow_le_of_le_one h0 h1.le (by unfold mult; split_ifs <;> norm_num)
  have hrest : ∏ w' ∈ Finset.univ.erase w, normAtPlace w' x ^ mult w' ≤ BallNormBound k C := by
    rw [BallNormBound, ← Finset.mul_prod_erase Finset.univ (fun w' => (max C 1) ^ mult w') (Finset.mem_univ w)]
    refine le_trans ?_ (le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
      (one_le_pow₀ (le_max_right _ _)))
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (normAtPlace_nonneg _ _) _)
      fun w _ => pow_le_pow_left₀ (normAtPlace_nonneg _ _) ((normAtPlace_le_norm_mixed x w).trans (hx.trans (le_max_left _ _))) _
  have hsplit : mixedEmbedding.norm x = normAtPlace w x ^ mult w * ∏ w' ∈ Finset.univ.erase w, normAtPlace w' x ^ mult w' := by
    rw [mixedEmbedding.norm_apply]
    exact (Finset.mul_prod_erase _ (fun w' => normAtPlace w' x ^ mult w') (Finset.mem_univ w)).symm
  have : mixedEmbedding.norm x < Real.exp c := by
    calc mixedEmbedding.norm x ≤ normAtPlace w x * BallNormBound k C := by
          rw [hsplit]; exact mul_le_mul hm hrest (Finset.prod_nonneg fun _ _ => pow_nonneg (normAtPlace_nonneg _ _) _) h0
      _ < Real.exp c / BallNormBound k C * BallNormBound k C := mul_lt_mul_of_pos_right (hlt.trans_le (min_le_right _ _)) hP
      _ = Real.exp c := div_mul_cancel₀ _ hP.ne'
  linarith

theorem inf_inv (C c : ℝ) (x y : EE k) (hxy : x * y = 1) (hx : ‖x‖ ≤ C) (hN : Real.exp c ≤ mixedEmbedding.norm x) :
    ‖y‖ ≤ (min 1 (Real.exp c / BallNormBound k C))⁻¹ := by
  have hβ : 0 < min 1 (Real.exp c / BallNormBound k C) := lt_min one_pos (div_pos (Real.exp_pos c) (zero_lt_PB C))
  rw [norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ => ?_
  have h1 : normAtPlace w x * normAtPlace w y = 1 := by rw [← map_mul, hxy, map_one]
  have hg := min_exp_div_PB_le_normAtPlace C c x hx hN w
  have hpos : 0 < normAtPlace w x := hβ.trans_le hg
  rw [eq_inv_of_mul_eq_one_right h1]
  exact inv_anti₀ hβ hg

theorem fin_T (R : ℝ) : {v : Pl k | q v ≤ R}.Finite := by
  have hf := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) ⌊R⌋₊
  refine (hf.preimage (f := fun v : Pl k => v.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext h)).subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq, q] at hv ⊢
  exact Nat.le_floor hv

theorem fin_one (hb : AdeleComponentProperties k) (v : Pl k) (hq : 2 ≤ q v) (x : v.adicCompletion k) (hx0 : x ≠ 0) (hx1 : ‖x‖ ≤ 1)
    (hx : 1 / q v < ‖x‖) : ‖x‖ = 1 := by
  have hv0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  set j : ℤ := - WithZero.log (Valued.v x)
  have hvj : Valued.v x = WithZero.exp (-j) := by simp [j, WithZero.exp_log hv0]
  have hn := ((hb.nrm v x).2.1 j).1 hvj
  have hq1 : (1 : ℝ) ≤ q v := by linarith
  rcases lt_trichotomy j 0 with h | h | h
  · exfalso
    have : q v ^ (1 : ℤ) ≤ q v ^ (-j) := zpow_le_zpow_right₀ hq1 (by omega)
    rw [zpow_one] at this
    linarith
  · rw [hn, h, neg_zero, zpow_zero]
  · exfalso
    have : q v ^ (-j) ≤ q v ^ (-1 : ℤ) := zpow_le_zpow_right₀ hq1 (by omega)
    rw [_root_.zpow_neg_one, ← hn] at this
    rw [one_div] at hx
    linarith

theorem exists_ne_zero_le_norm_adicCompletion (hb : AdeleComponentProperties k) (v : Pl k) (hq : 2 ≤ q v) (R : ℝ) : ∃ y : v.adicCompletion k, y ≠ 0 ∧ R ≤ ‖y‖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have hv : Valued.v (π : v.adicCompletion k) = WithZero.exp (-(1 : ℤ)) := by
    rw [v.valuedAdicCompletion_eq_valuation', hπ]
  have hn := ((hb.nrm v (π : v.adicCompletion k)).2.1 1).1 hv
  have hq1 : (1 : ℝ) < q v := by linarith
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn
    exact (zpow_pos (by linarith : (0 : ℝ) < q v) _).ne' hn.symm
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt R hq1
  refine ⟨((π : v.adicCompletion k) ^ J)⁻¹, inv_ne_zero (pow_ne_zero _ hne), ?_⟩
  rw [norm_inv, norm_pow, hn, _root_.zpow_neg_one, inv_pow, inv_inv]
  exact hJ.le

end GeneralLinearForms.Proofs₂.IdeleCompactness
