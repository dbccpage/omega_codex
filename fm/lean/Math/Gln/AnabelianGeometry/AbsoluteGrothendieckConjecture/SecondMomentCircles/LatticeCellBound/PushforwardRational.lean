import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.SharpBound

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r_rat {ι : Type} (μ : Dist p (Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p])
    (Sg : Set (Lat p ι)) (Y : C(Lat p ι, Lat p ι × Lat p ι)) (hR : Rat p μ) (hg : IsInd p g Sg) :
    Rat p (push p (res p μ g) Y) := by
  intro F T hF
  simp only [base_push_apply, base_res_apply]
  apply hR _ (Sg ∩ Y ⁻¹' T)
  intro x
  constructor
  · intro hx
    show g x * F (Y x) = 1
    rw [(hg x).1 hx.1, (hF (Y x)).1 hx.2, one_mul]
  · intro hx
    show g x * F (Y x) = 0
    by_cases h1 : x ∈ Sg
    · have h2 : Y x ∉ T := fun h => hx ⟨h1, h⟩
      rw [(hF (Y x)).2 h2, mul_zero]
    · rw [(hg x).2 h1, zero_mul]

theorem r_U2_mul_iff {w a : ℤ_[p]} (hw : w ∈ U2 p) : w * a ∈ U2 p ↔ a ∈ U2 p := by
  constructor
  · intro h
    show ‖a - 1‖ ≤ _
    have e : a - 1 = (w * a - 1) + (-((w - 1) * a)) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h ?_)
    rw [norm_neg, norm_mul]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hw
  · intro h
    show ‖w * a - 1‖ ≤ _
    have e : w * a - 1 = w * (a - 1) + (w - 1) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ hw)
    rw [norm_mul]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) h

theorem norm_unit_mul_add_le_iff {a d w : ℤ_[p]} {r : ℝ} (hw : ‖w‖ = 1) (hd : ‖d‖ ≤ r) :
    ‖w * a + d‖ ≤ r ↔ ‖a‖ ≤ r := by
  constructor
  · intro h
    have : ‖a‖ = ‖w * a‖ := by rw [norm_mul, hw, one_mul]
    rw [this]
    have e : w * a = (w * a + d) + (-d) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h ?_)
    rw [norm_neg]; exact hd
  · intro h
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ hd)
    rw [norm_mul, hw, one_mul]; exact h

theorem Pn_mul_Pn (a b : ℕ) : InvPrimePow₂ p a * InvPrimePow₂ p b = InvPrimePow₂ p (a + b) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [InvPrimePow₂]
  rw [← zpow_add₀ hp0]
  congr 1; push_cast; ring

theorem r_pow_sub_norm (hU1 : U1_Cut p) {a b : ℤ_[p]} (ha : a ∈ U2 p) (hb : b ∈ U2 p) (e : ℕ) :
    ‖a ^ (p ^ e) - b ^ (p ^ e)‖ = InvPrimePow₂ p e * ‖a - b‖ := by
  have hb1 : ‖b‖ = 1 := U2_norm hb
  have hbu : IsUnit b := PadicInt.isUnit_iff.mpr hb1
  set bi := Ring.inverse b
  have hbi : b * bi = 1 := Ring.mul_inverse_cancel b hbu
  have hbi1 : ‖bi‖ = 1 := by
    have := congrArg norm hbi
    rw [norm_mul, hb1, one_mul, norm_one] at this; exact this
  set w := a * bi
  have hw1 : ‖w - 1‖ = ‖a - b‖ := by
    have e1 : w - 1 = (a - b) * bi := by
      show a * bi - 1 = (a - b) * bi
      rw [sub_mul, hbi]
    rw [e1, norm_mul, hbi1, mul_one]
  have hw : w ∈ U2 p := by
    show ‖w - 1‖ ≤ _
    rw [hw1, show a - b = (a - 1) + (-(b - 1)) by ring]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha ?_)
    rw [norm_neg]; exact hb
  have key : a ^ (p ^ e) - b ^ (p ^ e) = b ^ (p ^ e) * (w ^ (p ^ e) - 1) := by
    have : b ^ (p ^ e) * w ^ (p ^ e) = a ^ (p ^ e) := by
      show b ^ (p ^ e) * (a * bi) ^ (p ^ e) = _
      rw [mul_pow, ← mul_assoc, mul_comm (b ^ (p ^ e)), mul_assoc, ← mul_pow, hbi, one_pow, mul_one]
    rw [mul_sub, this, mul_one]
  rw [key, norm_mul, norm_pow, hb1, one_pow, one_mul, hU1 w hw (p ^ e), hw1, Nat.cast_pow,
    PadicInt.norm_p_pow]

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
