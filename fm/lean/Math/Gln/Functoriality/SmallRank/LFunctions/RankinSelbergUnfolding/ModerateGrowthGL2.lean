import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.C2
variable {F : Type} [Field F] [NumberField F]
theorem inv_min_one_absDet_pow_le₂ (g : G F 2) (S : ℕ) : (min 1 (ad g) ^ S)⁻¹ ≤ MM g ^ S := by
  rw [← inv_pow]
  have a0 := ad_pos g
  refine pow_le_pow_left₀ (inv_nonneg.2 (le_min zero_le_one a0.le)) ?_ S
  rcases le_total 1 (ad g) with h | h
  · rw [min_eq_left h, inv_one]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [min_eq_right h]; exact (le_max_right _ _).trans (le_max_right _ _)
theorem unfoldable_of_moderateGrowth_glTwo (hM : FourierCoefficientMajorant) {φ' : G F 2 → ℂ} (a' : Au φ') {r : ℕ} {B : ℝ} (hG : HasModerateGrowth₃ r B φ') (m : ℕ) (b : Bool) :
    IsUnfoldable m b φ' := by
  intro l μ D DN hμ h1 hN φ hφ
  have h := ps_b (F := F) b
  obtain ⟨DP, hP⟩ := L2.exists_FD (2 - 1) μ
  obtain ⟨x₀, hx⟩ := unfoldingFirstStep_of_majorant hM F 2 m l b μ D DP r (by norm_num) hμ h1 hP
  obtain ⟨M, S, R', h3⟩ := fin4 (F := F) r
  obtain ⟨y₀, hy⟩ := fin2 (F := F) (n := 2) (by norm_num) (M + S)
  refine ⟨max x₀ (y₀ / 2 + ((m : ℝ) - (2 : ℕ)) / 2), fun s hs => ?_⟩
  obtain ⟨u1, u2, u3⟩ := hx φ φ' B hφ a' hG
  obtain ⟨-, u3⟩ := u3 s ((le_max_left _ _).trans_lt hs)
  have hA := mirabolicAutomorphic_whittaker_blockEmbedding h (pa_of_au hφ.toAu) (by norm_num) l
  set z := s - ((m : ℂ) - (2 : ℕ)) / 2 with hz
  have zr : y₀ ≤ 2 * z.re := by
    have := (le_max_right _ _).trans_lt hs
    rw [hz]; simp at this ⊢; linarith
  obtain ⟨N, R, hR, H⟩ := hy _ zr
  obtain ⟨L, L0, lev, hL⟩ := partialWhittakerCoefficient_weight_majorant hM l b (by norm_num) hφ
  obtain ⟨C, C0, hC⟩ := hL (N + R')
  set A : G F 2 → ℂ := fun x => PartialWhittakerCoefficient (χb F b) 2 φ (em l.le x) with eA
  have pA : IsMirabolicRationalInvariant A := by rintro _ ⟨γ, a, rfl⟩ g; exact hA.2 γ a g
  have pφ : IsMirabolicRationalInvariant φ' := by rintro _ ⟨γ, -, rfl⟩ g; exact a'.inv γ g
  set w₁ : G F 2 → ℝ≥0∞ := fun g => ENNReal.ofReal ((Tw M g)⁻¹ * wt L (-R') (lr g) * ad g ^ (2 * z.re) * (min 1 (ad g) ^ S)⁻¹)
  set w₂ : G F 2 → ℝ≥0∞ := fun g => ENNReal.ofReal (Tw M g * wt L R' (lr g) * min 1 (ad g) ^ S)
  have m1 : Measurable w₁ := (((((Tw_meas M).inv.mul (wt_meas L _)).mul (ad_cont.measurable.pow_const _)).mul
    ((measurable_const.min ad_cont.measurable).pow_const S).inv)).ennreal_ofReal
  have m2 : Measurable w₂ := (((Tw_meas M).mul (wt_meas L _)).mul
    ((measurable_const.min ad_cont.measurable).pow_const S)).ennreal_ofReal
  obtain ⟨-, c2, c3⟩ := chain F 2 (χb F b) μ DP DN A φ' w₁ w₂ (fun g => (wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) (by norm_num)
    h hμ hP hN hA.1 a'.cont pA pφ (.inl u2) m1 m2
    ((Complex.measurable_ofReal.comp (wt_meas _ _)).mul (cpow_meas z))
    (fun δ a g => by simp only [w₁, Tw_P M δ a, lr_P (by norm_num) δ a, ad_P δ a])
    (fun δ a g => by simp only [w₂, Tw_P M δ a, lr_P (by norm_num) δ a, ad_P δ a])
    (fun δ a g => by simp only [lr_P (by norm_num) δ a, ad_P δ a])
    (fun δ a g => by simp only [w₁, Tw_N M δ a, lr_N (by norm_num) δ a, ad_N δ a])
    (fun δ a g => by simp only [w₂, Tw_N M δ a, lr_N (by norm_num) δ a, ad_N δ a])
    (fun δ a g => by simp only [lr_N (by norm_num) δ a, ad_N δ a])
    (fun g => by
      have a0 := ad_pos g
      have t0 := Tw_pos M g
      have s0 : 0 < min 1 (ad g) ^ S := pow_pos (lt_min one_pos a0) S
      have w := fun k => wt_nonneg L k (lr g)
      simp only [w₁, w₂]
      rw [← ENNReal.ofReal_mul (by have := w (-R'); positivity)]
      have e : (Tw M g)⁻¹ * wt L (-R') (lr g) * ad g ^ (2 * z.re) * (min 1 (ad g) ^ S)⁻¹ *
          (Tw M g * wt L R' (lr g) * min 1 (ad g) ^ S) = wt L 0 (lr g) * ad g ^ (2 * z.re) := by
        have : wt L (-R') (lr g) * wt L R' (lr g) = wt L 0 (lr g) := by rw [wt_mul]; simp
        calc _ = ((Tw M g)⁻¹ * Tw M g) * (wt L (-R') (lr g) * wt L R' (lr g)) * ad g ^ (2 * z.re) *
              ((min 1 (ad g) ^ S)⁻¹ * min 1 (ad g) ^ S) := by ring
          _ = _ := by rw [inv_mul_cancel₀ t0.ne', this, inv_mul_cancel₀ s0.ne']; ring
      rw [e, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos a0, Complex.norm_real, Real.norm_of_nonneg (w 0), mul_pow,
        sq (wt L 0 (lr g)), wt_mul, ← Real.rpow_natCast, ← Real.rpow_mul a0.le]
      refine le_of_eq ?_
      congr 2
      all_goals first | rfl | (push_cast; ring) | norm_num)
    (H h1 hP (C := C ^ 2) ((hA.1.measurable.enorm.pow_const 2).mul m1) (fun δ a g => by
      simp only [Pi.mul_apply, w₁, Tw_P M δ a, lr_P (by norm_num) δ a, ad_P δ a, pA δ a]) L0 (sq_nonneg _) fun g => by
      have a0 := ad_pos g
      have s0 := small2_nonneg (F := F) (n := 2) (by norm_num) g
      have s1 : small2 g ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have w := fun k => wt_nonneg L k (lr g)
      have t1 := Tw_inv M g
      have t2 := inv_min_one_absDet_pow_le₂ g S
      have mm := zero_le_MM g
      have ti : 0 ≤ (Tw M g)⁻¹ := (inv_pos.2 (Tw_pos M g)).le
      have si : 0 ≤ (min 1 (ad g) ^ S)⁻¹ := (inv_pos.2 (pow_pos (lt_min one_pos a0) S)).le
      simp only [Pi.mul_apply, w₁]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ (C * small2 g ^ (N + R') * wt L (N + R' : ℕ) (lr g)) ^ 2 *
            ((Tw M g)⁻¹ * wt L (-R') (lr g) * ad g ^ (2 * z.re) * (min 1 (ad g) ^ S)⁻¹) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC g) 2) (by have := w (-R'); positivity)
        _ = C ^ 2 * (small2 g ^ ((N + R') * 2) * ((Tw M g)⁻¹ * (min 1 (ad g) ^ S)⁻¹) * ad g ^ (2 * z.re)) *
            (wt L (N + R' : ℕ) (lr g) * wt L (N + R' : ℕ) (lr g) * wt L (-R') (lr g)) := by ring
        _ ≤ C ^ 2 * (small2 g ^ N * (MM g ^ M * MM g ^ S) * ad g ^ (2 * z.re)) * wt L R (lr g) := by
            rw [wt_mul, wt_mul]
            have : (R : ℝ) ≤ N := by exact_mod_cast hR
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
              (pow_le_pow_of_le_one s0 s1 (by omega)) (mul_le_mul t1 t2 si (by positivity)) (mul_nonneg ti si)
              (by positivity)) (by positivity)) (sq_nonneg _)) (wt_mono ?_ _) (w _) (by positivity)
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) R']
        _ = _ := by rw [pow_add])
    (h3 h1 hP a' hG L0)
  have w1 : ∀ g : G F 2, Lev L (lr g) → (wt L 0 (lr g) : ℂ) = 1 := fun g e => by simp [wt, e]
  have e1 : ∀ g : G F 2, A g * φ' g * ((wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) = A g * φ' g * (ad g : ℂ) ^ z := fun g => by
    by_cases e : A g = 0
    · simp [e]
    · rw [w1 g (lev g e), one_mul]
  have e2 : ∀ g : G F 2, PartialWhittakerCoefficient (χb F b) 1 A g * PartialWhittakerCoefficient (χb F b)⁻¹ 1 φ' g * ((wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) =
      PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) * PartialWhittakerCoefficient (χb F !b) 1 φ' g * (ad g : ℂ) ^ z := fun g => by
    rw [χb_not, ← u1]
    by_cases e : Lev L (lr g)
    · rw [w1 g e, one_mul]
    · have : PartialWhittakerCoefficient (χb F b) 1 A g = 0 := by
        rw [PartialWhittakerCoefficient]
        refine (integral_congr_ae (.of_forall fun u => ?_)).trans (integral_zero _ _)
        have : A (u.1.1 * g) = 0 := of_not_not fun k => e (apply_VV_mul_of_nInv (lr_N (by norm_num)) u g ▸ lev _ k)
        simp only [this, zero_mul]
      simp [this]
  simp only [e1, e2] at c2 c3
  exact ⟨c2, u3.trans c3⟩
end RankinSelbergTheory.GlobalIntegralRelations
