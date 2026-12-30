import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.CoordinateFiniteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_z1 → St_tor := by
  intro hb' hl' hz k _ _ _ n p C hp hpn
  have hb := hb' k
  have hl := hl' k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let σ : Fin (m + 1) → ℝ := fun j => if j.val = 0 then 2 else κf p j.val
  have hσ : ∀ j, 1 < σ j := by
    intro j
    simp only [σ]
    split_ifs with h0
    · norm_num
    · by_cases hj : j.val < p
      · simp only [κf, hj, if_true, if_neg h0]
        have : (1 : ℝ) ≤ j.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        linarith
      · linarith [κf_up hp (show p ≤ j.val by omega)]
  choose Nf hNf using fun j => hz k (σ j) (hσ j)
  refine ⟨∑ j, Nf j, fun M => ?_⟩
  set N := ∑ j, Nf j with hN
  have hNj : ∀ j, Nf j ≤ N := fun j => Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  let w : Fin (m + 1) → (Ad k)ˣ → ℝ := fun j a => if j.val < p then (if j.val = 0 then 1 else
    ({a : (Ad k)ˣ | a.val ∈ box C}.indicator 1 a)) else gz N M a.val
  let ψ : Fin (m + 1) → (Ad k)ˣ → ℝ≥0∞ := fun j a => ENNReal.ofReal (w j a * Real.exp (κf p j.val * ln a))
  have hw : ∀ j, Measurable (w j) := by
    intro j
    by_cases h1 : j.val < p
    · by_cases h2 : j.val = 0
      · simp only [w, if_pos h1, if_pos h2]; exact measurable_const
      · simp only [w, if_pos h1, if_neg h2]
        exact measurable_const.indicator (Units.continuous_val.measurable (box_meas hb C))
    · simp only [w, if_neg h1]; exact GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.measurable_decayWeight_units hb N M
  have hψ : ∀ j, Measurable (ψ j) := fun j =>
    ((hw j).mul (Real.measurable_exp.comp (measurable_const.mul hl.cont.measurable))).ennreal_ofReal
  have hψ0 : ∀ a, ψ 0 a = 1 := by intro a; simp [ψ, w, κf, hp]
  have hw0 : ∀ j a, 0 ≤ w j a := by
    intro j a; simp only [w]; split_ifs
    · norm_num
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · exact GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.decayWeight_nonneg_adele _ _ _
  have hψfin : ∀ i : Fin m, ∫⁻ a, ψ i.succ a ∂Measure.haar < ⊤ := by
    intro i
    have hs : (i.succ : Fin (m + 1)).val ≠ 0 := by simp
    by_cases h1 : (i.succ : Fin (m + 1)).val < p
    · have e : ∀ a, ψ i.succ a = ENNReal.ofReal ({a : (Ad k)ˣ | a.val ∈ box C}.indicator 1 a * Real.exp (σ i.succ * ln a)) := by
        intro a; simp only [ψ, w, σ, h1, hs, if_true, if_false]
      simp_rw [e]
      exact low_fin C (Nf i.succ) _ (hNf i.succ 1)
    · have e : ∀ a, ψ i.succ a = ENNReal.ofReal (gz N M a.val * Real.exp (σ i.succ * ln a)) := by
        intro a; simp only [ψ, w, σ, h1, hs, if_false]
      simp_rw [e]
      exact up_fin (hNj i.succ) M _ (hNf i.succ M)
  have hV : ∫⁻ a, f0 k C a * ind (p * ln a) ∂Measure.haar < ⊤ :=
    lintegral_firstCoordinate_lt_top hb hl C hp (Nf 0) (by have := hNf 0 1; simpa [σ] using this)
  refine ⟨(cH k hl p (m + 1) : ℝ≥0∞) * ((∫⁻ a, f0 k C a * ind (p * ln a) ∂Measure.haar) *
      ∏ i : Fin m, ∫⁻ a, ψ i.succ a ∂Measure.haar),
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top hV (ENNReal.prod_lt_top fun i _ => hψfin i)), fun ρ hρ => ?_⟩
  let Hf : ℝ → ℝ≥0∞ := fun y => ρ y * ENNReal.ofReal (Real.exp (-(((m + 1 : ℕ) : ℝ) - p) * y))
  have hHf : Measurable Hf :=
    hρ.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  let G : (Fin (m + 1) → (Ad k)ˣ) → ℝ≥0∞ := fun u =>
    f0 k C (u 0) * Hf (p * ln (u 0) + WeightedCoordinateSum p (m + 1) (torusLogNorm u)) * ∏ j, ψ j (u j)
  have hG : Measurable G := by
    have h1 : Measurable fun u : Fin (m + 1) → (Ad k)ˣ => (p : ℝ) * ln (u 0) + WeightedCoordinateSum p (m + 1) (torusLogNorm u) :=
      ((continuous_const.mul (hl.cont.comp (continuous_apply 0))).add (continuous_weightedCoordinateSum hl p)).measurable
    exact (((f0_meas hb hl C).comp (measurable_pi_apply 0)).mul (hHf.comp h1)).mul
      (Finset.measurable_prod _ fun j _ => (hψ j).comp (measurable_pi_apply j))
  calc _ ≤ ∫⁻ t, G (fw k p t) ∂(Measure.pi fun _ : Fin (m + 1) => (Measure.haar : Measure (Ad k)ˣ)) := by
        rw [← lintegral_indicator (measurableSet_Rd hb hl C p)]
        refine lintegral_mono fun t => ?_
        by_cases ht : Rd k (m + 1) C p t
        · rw [Set.indicator_of_mem (show t ∈ {t | Rd k (m + 1) C p t} from ht)]
          set u := fw k p t with hu
          have hu0 : u 0 = t 0 := by simp [hu, fw, hp]
          have hln0 : torusLogNorm u 0 = ln (u 0) := by have := torusLogNorm_fin hl u 0; simpa using this
          have hf0 : f0 k C (u 0) = 1 := by
            have h := ht 0 (by simpa using hp)
            rw [Sq_fin hl] at h
            have e : PartialSumSucc (torusLogNorm t) (0 : Fin (m + 1)).val / (((0 : Fin (m + 1)).val : ℝ) + 1) = ln (t 0) := by
              have := torusLogNorm_fin hl t 0; simp [PartialSumSucc] at this ⊢; exact this
            rw [e] at h
            simp only [f0, Set.indicator]
            rw [if_pos (by rw [hu0]; exact h)]; rfl
          have hw' : ∏ j, w j (u j) = ∏ i : Fin (m + 1) with p ≤ i.val, gz N M (rt t i).val := by
            rw [Finset.prod_filter]
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases h1 : j.val < p
            · rw [if_neg (show ¬ p ≤ j.val by omega)]
              by_cases h2 : j.val = 0
              · simp only [w, if_pos h1, if_pos h2]
              · simp only [w, h1, h2, if_true, if_false]
                have h := ht j h1
                rw [Sq_fin hl] at h
                rw [Set.indicator_of_mem (show u j ∈ {a : (Ad k)ˣ | a.val ∈ box C} by
                  show (fw k p t j).val ∈ box C
                  simp only [fw, h1, h2, if_true, if_false]; exact h)]
                rfl
            · rw [if_pos (show p ≤ j.val by omega)]
              simp only [w, h1, if_false, hu, fw]; rfl
          have hPr : 0 ≤ ∏ i : Fin (m + 1) with p ≤ i.val, gz N M (rt t i).val :=
            Finset.prod_nonneg fun i _ => GeneralLinearForms.Proofs₂.TorusIntegralRootProduct.decayWeight_nonneg_adele _ _ _
          have hK := K_fin hl hp hpn u
          have hIE := modulus_exponent_sum_eq hl hp hpn t
          have hIL := sum_log_norm_eq_weighted_coordinate_sum hl hp hpn t
          simp only [G, ψ]
          rw [hf0, one_mul, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg (hw0 j _) (Real.exp_pos _).le),
            Finset.prod_mul_distrib, ← Real.exp_sum, hK, hw', hIE, ← hln0, ← hIL]
          apply le_of_eq
          rw [Real.exp_add, show ∀ X A B : ℝ, X * (Real.exp A * Real.exp B) = X * Real.exp B * Real.exp A from
            fun X A B => by ring, ENNReal.ofReal_mul (mul_nonneg hPr (Real.exp_pos _).le)]
          simp only [Hf]
          ring
        · rw [Set.indicator_of_notMem (show t ∉ {t | Rd k (m + 1) C p t} from ht)]
          exact bot_le
    _ = cH k hl p (m + 1) * ∫⁻ u, G u ∂(Measure.pi fun _ : Fin (m + 1) => (Measure.haar : Measure (Ad k)ˣ)) :=
        chg hl p G hG
    _ = cH k hl p (m + 1) * ((∫⁻ a, f0 k C a * ind (p * ln a) ∂Measure.haar) * (∫⁻ y, Hf y) *
          ∏ i : Fin m, ∫⁻ a, ψ i.succ a ∂Measure.haar) := by
        rw [← splitC hl hp (f0 k C) (f0_meas hb hl C) (f0_inv hl C) Hf hHf ψ hψ hψ0]
    _ = _ := by simp only [Hf]; ring

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
