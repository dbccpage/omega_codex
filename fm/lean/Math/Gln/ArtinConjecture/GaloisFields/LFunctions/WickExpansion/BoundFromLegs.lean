import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.SeriesAgreement
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegsBoundConsequence
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B}

theorem tame_mono {c : Consts} {i : W.Fam} {n n' : ℕ} (h : n ≤ n') {a : B.P → ℂ}
    (ha : Tame W c i n a) : Tame W c i n' a := by
  obtain ⟨m, s, d, u, J, hm, h1, h2⟩ := ha
  exact ⟨m, s, d, u, J, hm.trans h, h1, h2⟩

theorem eta_zero {Y : ℝ} (hY : 0 < Y) {x : ℝ} (hx : Real.exp 1 * Y < x) : η₀ (Real.log (x / Y)) = 0 := by
  have h : Real.exp 1 < x / Y := (lt_div_iff₀ hY).2 hx
  have h1 : 1 ≤ Real.log (x / Y) := by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans h)]; exact h.le
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem eta_one {Y : ℝ} (hY : 0 < Y) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ Y) : η₀ (Real.log (x / Y)) = 1 := by
  have h : Real.log (x / Y) ≤ 0 := Real.log_nonpos (div_nonneg h0 hY.le) ((div_le_one hY).2 hx)
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_eq {R : Type} [CommRing R] [Algebra ℂ R] (hmono : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (Φ : MvPowerSeries B.P R) (a : B.P → ℂ) {Y : ℝ} (hY : 0 < Y) :
    cut Φ a Y = ∑ μ ∈ ((hmono B.toPlaces hB).2.1 (Real.exp 1 * Y)).2.toFinset,
      ((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • MvPowerSeries.coeff μ Φ := by
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_contra h
  exact hμ (by simp [eta_zero hY (not_le.1 h)])

theorem E_sum {i : W.Fam} {J : Type} (s : Finset J) (w : J → ℂ) (f : J → W.Pt i → ℂ) :
    W.E i (∑ j ∈ s, w j • f j) = ∑ j ∈ s, w j * W.E i (f j) := by
  simp only [TowerWithFamilies.E, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => by ring

theorem main_bound (hT : MeanValueTheory.BasicEstimatesConjunction) (hL : LabelledConfigurationBounds.LegsBound) : LabelledConfigurationBounds.BiasedMeanEstimate := by
  intro c
  obtain ⟨f₁, hf₁⟩ := hL c
  obtain ⟨f₂, hf₂⟩ := hf₁ (max f₁ 1) (le_max_left _ _)
  refine ⟨f₂, fun e₂ he₂ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hf₂ e₂ he₂
  refine ⟨max N₀ ⌈2 * max f₁ 1⌉₊, fun B W hN hW nB => ?_⟩
  have hN1 : N₀ ≤ W.N := (le_max_left _ _).trans hN
  have hN2 : 2 * max f₁ 1 ≤ (W.N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hN))
  have he1 : (1 : ℝ) ≤ max f₁ 1 := le_max_right _ _
  set e₁ := max f₁ 1
  set n := W.N * c.A
  intro ε hε
  obtain ⟨K, T₀, hK, hb⟩ := hN₀ B W hN1 hW (max nB (3 * n)) ε hε
  refine ⟨((n : ℝ) + 1) ^ 3 * K, max T₀ 3, by positivity, fun i hi a ha => ?_⟩
  have hT0 : T₀ ≤ W.T i := (le_max_left _ _).trans hi
  have hT3 : (3 : ℝ) ≤ W.T i := (le_max_right _ _).trans hi
  have hTp : 0 < W.T i := by linarith
  have hmono : MeanValueSeriesProperties.Mono := hT.1.1
  have hY : 0 < W.X i ^ (c.A - 1) := pow_pos (pow_pos hTp _) _
  have h1Y : W.T i ≤ W.T i ^ e₁ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ W.T i) he1
  have hYZ : W.T i ^ e₁ ≤ W.X i ^ (1 / 2 : ℝ) := by
    rw [TowerWithFamilies.X, ← Real.rpow_natCast_mul hTp.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hn : Real.exp 1 * W.X i ^ (c.A - 1) < W.T i ^ (n + 1) := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    calc Real.exp 1 * W.X i ^ (c.A - 1) < W.T i * W.X i ^ (c.A - 1) :=
          mul_lt_mul_of_pos_right (h3.trans_le hT3) hY
      _ = W.T i ^ (W.N * (c.A - 1) + 1) := by rw [TowerWithFamilies.X, ← pow_mul, pow_succ']
      _ ≤ W.T i ^ (n + 1) := pow_le_pow_right₀ (by linarith)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) 1)
  have hag := quadraticExpSeries_agree hT.1.2.1 hmono hW.pl (fun p (z : W.Pt i) => W.x i p z.2)
    (fun p z => W.x i p z.2 - β W c i e₂ p z) n (by linarith : (1 : ℝ) ≤ W.T i) h1Y hYZ hn
    (fun p hp => by funext z; rw [β, if_neg (not_lt.2 hp), sub_zero])
  set F := ((hmono B.toPlaces hW.pl).2.1 (Real.exp 1 * W.X i ^ (c.A - 1))).2.toFinset with hF
  set r := Finset.range (n + 1) with hr
  have ecut : cut (V0 W c i e₂) a (W.X i ^ (c.A - 1)) = ∑ x ∈ r ×ˢ r ×ˢ r,
      (((x.1.factorial : ℂ)⁻¹) * ((x.2.1.factorial : ℂ)⁻¹) * ((x.2.2.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ x.2.2) •
        cut (legSer W c i e₁ e₂ x.1 x.2.1 x.2.2) a (W.X i ^ (c.A - 1)) := by
    simp only [cut_eq hmono hW.pl _ a hY, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ' : (len μ : ℝ) ≤ Real.exp 1 * W.X i ^ (c.A - 1) := by simpa [hF] using hμ
    rw [V0, hag μ hμ', map_sum, Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, Finset.smul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [coeff_csmul, smul_comm]
    rfl
  rw [ecut, E_sum]
  refine (norm_sum_le _ _).trans ?_
  have hB1 : ∀ x ∈ r ×ˢ r ×ˢ r, ‖(((x.1.factorial : ℂ)⁻¹) * ((x.2.1.factorial : ℂ)⁻¹) *
      ((x.2.2.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ x.2.2) *
        W.E i (cut (legSer W c i e₁ e₂ x.1 x.2.1 x.2.2) a (W.X i ^ (c.A - 1)))‖ ≤ K * W.T i ^ ε := by
    intro x hx
    simp only [hr, Finset.mem_product, Finset.mem_range] at hx
    have h := hb i hT0 a (tame_mono (le_max_left _ _) ha) x.1 x.2.1 x.2.2 (le_trans (by omega) (le_max_right _ _))
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) h
    have hf : ∀ m : ℕ, ‖((m.factorial : ℂ)⁻¹)‖ ≤ 1 := fun m => by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast m.factorial_pos)
    have hh : ‖(-(1 / 2 : ℂ)) ^ x.2.2‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by norm_num)
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
      (norm_nonneg _) hh
  refine (Finset.sum_le_card_nsmul _ _ _ hB1).trans (le_of_eq ?_)
  simp only [hr, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem int_bound (hT : MeanValueTheory.BasicEstimatesConjunction) (hP : LabelledConfigurationBounds.BiasedMeanEstimate) : LabelledConfigurationBounds.IntegratedMeanBound := by
  intro c
  obtain ⟨e₀, he₀⟩ := hP c
  refine ⟨e₀, fun e₂ he₂ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := he₀ e₂ he₂
  refine ⟨N₀, fun B W hN hW nB => ?_⟩
  intro ε hε
  obtain ⟨K, T₀, hK, hb⟩ := hN₀ B W hN hW nB ε hε
  refine ⟨K, T₀, hK, fun i hi U _ m G a hG hmeas htame hvan => ?_⟩
  have hmono : MeanValueSeriesProperties.Mono := hT.1.1
  obtain ⟨K₁, hK₁⟩ := (hT.2.2.2.2.2.1 B c W hW nB).1
  have hTp : 0 < W.T i := lt_of_lt_of_le two_pos (hW.T1 i)
  have hY : 0 < W.X i ^ (c.A - 1) := pow_pos (pow_pos hTp _) _
  set Y := W.X i ^ (c.A - 1)
  set F := ((hmono B.toPlaces hW.pl).2.1 (Real.exp 1 * Y)).2.toFinset with hF
  have hbd : ∀ μ : B.P →₀ ℕ, ∃ C : ℝ, ∀ u, ‖mono (a u) μ‖ ≤ C := by
    intro μ
    refine ⟨∏ p ∈ μ.support, (K₁ * (nm p : ℝ) ^ (-c.ϑ)) ^ μ p, fun u => ?_⟩
    simp only [mono, Finsupp.prod, norm_prod, norm_pow]
    exact Finset.prod_le_prod₀ (fun p _ => pow_nonneg (norm_nonneg _) _)
      fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hK₁ i (a u) (htame u) p) _
  have hmm : ∀ μ : B.P →₀ ℕ, Measurable fun u => mono (a u) μ := fun μ => by
    simp only [mono, Finsupp.prod]
    exact Finset.measurable_prod _ fun p _ => (hmeas p).pow_const _
  have hint : ∀ μ : B.P →₀ ℕ, Integrable (fun u => G u * mono (a u) μ) m := fun μ => by
    obtain ⟨C, hC⟩ := hbd μ
    exact hG.mul_bdd (hmm μ).aestronglyMeasurable (ae_of_all _ hC)
  have key : ∀ μ : B.P →₀ ℕ, (η₀ (Real.log (len μ / Y)) : ℂ) * ∫ u, G u * mono (a u) μ ∂m =
      ∫ u, G u * mono (a u) μ ∂m := by
    intro μ
    by_cases h : (len μ : ℝ) ≤ Y
    · rw [eta_one hY (Nat.cast_nonneg _) h]; simp
    · rw [hvan μ (not_le.1 h)]; simp
  have e1 : coefficientwiseIntegralV W c i e₂ m G a = ∑ μ ∈ F, (∫ u, G u * mono (a u) μ ∂m) •
      MvPowerSeries.coeff μ (V0 W c i e₂) := by
    refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
    simp only [hF, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra h
    refine hμ ?_
    simp only
    rw [← key μ, eta_zero hY (not_le.1 h)]
    simp
  have e2 : W.E i (coefficientwiseIntegralV W c i e₂ m G a) = ∫ u, G u * W.E i (cut (V0 W c i e₂) (a u) Y) ∂m := by
    simp only [cut_eq hmono hW.pl _ _ hY, E_sum, e1, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← key μ, ← integral_const_mul, ← integral_mul_const]
      congr 1
      funext u
      ring
    · intro μ _
      have := ((hint μ).const_mul ((η₀ (Real.log (len μ / Y)) : ℂ))).mul_const
        (W.E i (MvPowerSeries.coeff μ (V0 W c i e₂)))
      refine this.congr (ae_of_all _ fun u => ?_)
      ring
  rw [e2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hG.norm.const_mul _) (ae_of_all _ fun u => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb i hi (a u) (htame u)) (norm_nonneg _)

end ArtinGaloisProofs.LegsBoundConsequence

namespace ArtinGalois.MeanValueTheory

theorem biasedMeanEstimateReduction_holds : ArtinGalois.MeanValueTheory.BiasedMeanEstimateReduction := by
  unfold ArtinGalois.MeanValueTheory.BiasedMeanEstimateReduction
  intro hT _ hL
  exact ArtinGaloisProofs.LegsBoundConsequence.main_bound hT hL

theorem integratedMeanBoundReduction_holds : ArtinGalois.MeanValueTheory.IntegratedMeanBoundReduction := by
  unfold ArtinGalois.MeanValueTheory.IntegratedMeanBoundReduction
  intro hT hP
  exact ArtinGaloisProofs.LegsBoundConsequence.int_bound hT hP

end ArtinGalois.MeanValueTheory
