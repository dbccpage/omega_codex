import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ProductFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Base
open scoped Matrix.Norms.Operator
open Same
namespace Same
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ} {D : Data k n} {h : n + 1 < m} {ε : ℝ} (X : ConverseChoices D h ε)
lemma deg {g b y : G k m} (hb : X.β b ≠ 0) (hy : X.κ y ≠ 0) (hf : X.f₀ (g * off D.S b * (off D.S y)⁻¹) ≠ 0) : |lnd g - lnd y| ≤ 2 * ε := by
  have b1 := (X.beta.2.2.2.2.2 b).2 hb
  have e := abs_le.1 (X.seed.2.2.2.2.2.1 _ hf).1
  rw [logNormDet_mul_eq, logNormDet_mul_eq, logNormDet_inv, logNormDet_off_of_mem_maximalCompact (X.kern.supp y hy).2.2.1, logNormDet_off_of_mem_maximalCompact fun v _ => (b1.1.2.2 v).1] at e
  have := abs_le.1 b1.2
  exact abs_le.2 ⟨by linarith, by linarith⟩
lemma cut_same {η : ℝ → ℂ} {x : ℝ} (hη : ∀ s, |s| ≤ 1 → η s = 1) {g : G k m} (hg : |lnd g + x| ≤ 1 / 2) :
    opD D.S X.β (opS D.S (near η x X.κ) X.f₀) g = opD D.S X.β (opS D.S X.κ X.f₀) g := by
  refine congrArg _ (funext fun b => ?_)
  by_cases hb : X.β b = 0
  · simp [hb]
  refine congrArg _ (congrArg _ (funext fun y => ?_))
  by_cases hy : X.κ y = 0
  · simp [near, hy]
  by_cases hf : X.f₀ (g * off D.S b * (off D.S y)⁻¹) = 0
  · simp [hf]
  have := abs_le.1 (deg X hb hy hf); have := abs_le.1 hg; have := small X
  rw [near, hη _ (abs_le.2 ⟨by linarith, by linarith⟩), one_mul]
lemma row_box {η : ℝ → ℂ} {x : ℝ} {g : G k m} (hg : opD D.S X.β (opS D.S (near η x X.κ) X.f₀) g ≠ 0) (i) : lastRow₄ g i ∈ box (2 * 2 * 2) := by
  obtain ⟨b, hb, e⟩ := exists_ne_zero_of_convolution_ne_zero₄ hg
  obtain ⟨y, hy, e⟩ := exists_ne_zero_of_convolution_ne_zero₄ e
  obtain ⟨-, u, hu, nr⟩ := X.seed.2.2.2.2.2.1 _ e
  have s : ε ≤ 1 / 2 := (small X).trans (by norm_num)
  have y1 := X.kern.supp y (right_ne_zero_of_mul hy)
  have := ((near_bd nr s).1.mul (Bd.off (S := D.S) ⟨(inf_le y1.1 s).1, y1.2.1⟩)).mul (near_bd (near_off D.S ((X.beta.2.2.2.2.2 b).2 hb).1) s).2
  rw [← lastRow_unipotent_mul_of_pos (by omega) hu, lastRow_eq_of_pos (by omega)]
  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at this
  simpa only [mul_assoc] using this.box _ _
lemma row_inf (S) (g : G k m) (i) : pinf (lastRow₄ (off S g) i) = pinf (lastRow₄ g i) := by
  have M := fun g => (((reductionTheory_matrix_holds (Ad k) m).map _ pinf).2.2.2 g).1
  exact congrFun ((M _).symm.trans ((congrArg lastRow₄ (infiniteComponent_off S g)).trans (M _))) i
lemma row_v (v : Pl k) (g : G k m) : (fun i => pv v (lastRow₄ g i)) = lastRow₄ (gv v g) := (((reductionTheory_matrix_holds (Ad k) m).map _ (pv v)).2.2.2 g).1.symm
end Same

theorem s_same (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (H : St_ht k) : St_same k := by
  intro n m h D ε X
  have hm : 0 < m := by omega
  obtain ⟨c, C, kir⟩ := X.loc.kirillovEstimate
  have C0 : 0 ≤ C := by by_contra e; nlinarith [(kir 0).1, norm_nonneg (c 0)]
  refine ⟨c, C + (2 * 2 * 2) ^ Module.finrank ℚ k * C ^ D.S.card, fun t => ⟨(kir t).1.trans (by gcongr; exact le_add_of_nonneg_right (by positivity)), fun τ h0 h1 η x _ _ hη => ?_⟩⟩
  obtain ⟨k1, k2⟩ := (kir t).2 τ h0 h1
  have e : X.T (near η x X.κ) (act (X.Λ t) (X.f τ)) = _ := (congrArg _ (act_placeProduct D.sets.1 (X.loc.on.2 t) _ _)).trans
    (converseOperator_placeProduct X _ _ (dependsOnlyOnPlaces_act D.sets.1 (X.loc.on.2 t) (X.loc.fn τ h0 h1).2.2.1))
  have e' : X.E = _ := converseOperator_placeProduct X _ _ (X.loc.fn 1 one_ne_zero norm_one.le).2.2.1
  simp only [e, e', tp]
  refine ⟨fun g hg => ?_, fun z p hp hx => ?_⟩
  · obtain ⟨l1, -, l2⟩ := k2 g (left_ne_zero_of_mul hg)
    have r := row_box X (right_ne_zero_of_mul hg)
    refine ⟨(H.le m (lastRow₄ g) (2 * 2 * 2) D.S (fun v => C * if v ∈ D.L then (D.ℓ : ℝ) ^ (t / m : ℝ) else 1) ((H.prim m g).2 hm) (by norm_num) (fun i => ?_) fun v => ?_).trans ?_, l1⟩
    · rw [← row_inf D.S]; exact (r i).1
    · rw [row_v]
      by_cases hv : v ∈ D.S
      · simp only [hv, if_true]; exact l2 v hv
      · have := localComponent_off D.S v g
        simp only [hv, if_false] at this ⊢
        rw [← this, ← row_v]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (r i).2 v
    · have l : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast le_trans (by norm_num) D.big.1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.inter_eq_right.2 D.sets.1, Finset.prod_const, ← mul_assoc,
        ← Real.rpow_mul_natCast (by positivity)]
      refine mul_le_mul (le_add_of_nonneg_left C0) (Real.rpow_le_rpow_of_exponent_le l ?_) (by positivity) (by positivity)
      rw [mul_comm, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.big.2.1) (by positivity)
  · by_cases e0 : act X.μ (act (X.Λ t) (X.F τ)) (blockScalarDiagonal m z * p) = 0
    · rw [← mul_assoc, ← k1 z p hp, e0, zero_mul, zero_mul]
    · rw [cut_same X hη ((k2 _ e0).2.1 ▸ hx), k1 z p hp, mul_assoc]

end GeneralLinearForms.Steinberg
