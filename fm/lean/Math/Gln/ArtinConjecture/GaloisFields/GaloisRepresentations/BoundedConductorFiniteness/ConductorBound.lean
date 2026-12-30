import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
set_option autoImplicit false
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂

theorem q_gt_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  unfold LocalCorrespondence.LF.q
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  omega

theorem cpow_int_inj (x : LocalCorrespondence.LF) {A B : ℤ} (h : (x.q : ℂ) ^ (-((A : ℂ) * 1)) = (x.q : ℂ) ^ (-((B : ℂ) * 1))) : A = B := by
  have hq : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x
  simp only [mul_one] at h
  rw [show (-(A : ℂ)) = ((-A : ℤ) : ℂ) by push_cast; ring, show (-(B : ℂ)) = ((-B : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast, Complex.cpow_intCast] at h
  have h' : ((x.q : ℝ) ^ (-A) : ℝ) = (x.q : ℝ) ^ (-B) := by
    apply Complex.ofReal_injective; push_cast; exact h
  have := zpow_right_injective₀ (by linarith : (0 : ℝ) < x.q) (ne_of_gt hq) h'
  omega

theorem isCond_unique {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} {f f' : ℕ} (h : WeilDeligneDictionary.IsCond V f) (h' : WeilDeligneDictionary.IsCond V f') : f = f' := by
  obtain ⟨L, hL⟩ := h.1
  have := (h.2 L hL).symm.trans (h'.2 L hL)
  exact_mod_cast this

theorem cond_bound (hLLC : LocalCorrespondence.LLC) (hC : WeilDeligneDictionary.Conductors) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n c : ℕ) : ∃ C : ℕ, ∀ (m : ℕ) (U : WD x m), m ≤ n → ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D U c →
      ∃ f, WeilDeligneDictionary.IsCond U f ∧ f ≤ C := by
  obtain ⟨d, hd⟩ := hC.2.1 x D
  refine ⟨c + n * d.natAbs, fun m U hm hU => ?_⟩
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 x).2.2
  obtain ⟨f, c', hf, hc', he⟩ := (hC.2.2 a ε r hL).1 x D m U Φ d hΦ hd
  obtain ⟨b, f', hf', he'⟩ := hU Φ hΦ
  refine ⟨f, hf, ?_⟩
  have h0 := (he 0).symm.trans (he' 0)
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  have h1 := (he 1).symm.trans (he' 1)
  rw [h0] at h1
  have hb : b ≠ 0 := h0 ▸ hc'
  have h2 := mul_left_cancel₀ hb h1
  have h3 : ((f : ℤ) + m * d) = f' := by
    apply cpow_int_inj x
    rw [← h2]; push_cast; ring_nf
  have : (m : ℤ) * d ≥ -(n * d.natAbs) := by
    have h4 : (m : ℤ) * d ≥ -((m : ℤ) * d.natAbs) := by
      rw [Int.natCast_natAbs]
      nlinarith [neg_abs_le d, (by positivity : (0 : ℤ) ≤ m)]
    have : (m : ℤ) * d.natAbs ≤ n * d.natAbs := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    linarith
  have : (f : ℤ) ≤ c + n * d.natAbs := by
    have := abs_le.mp hf'
    linarith [this.2]
  exact_mod_cast this

end ArtinGaloisProofs.BoundedConductorFiniteness₂
