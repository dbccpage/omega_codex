import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.LowerBoundNearExceptionalZero
open ArtinGalois.AW ArtinGalois.AW.Places

theorem bar_bar {B : Places} (p : B.P) : bar (bar p) = p := by
  obtain ⟨⟨v, s, m⟩, hp⟩ := p
  by_cases h : B.split v
  · simp [bar, h]; rfl
  · simp [bar, h]; rfl

theorem norm_sh {B : Places} (a : B.P → ℂ) (u : ℂ) (hu : u.re ≠ 0) (p : B.P) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_re_ne_zero _ (by simpa using hu)]
  simp

theorem norm_pairing_shift_star_le {B : Places} (a b : B.P → ℂ) (u : ℂ) (hu : 0 < u.re)
    (ha : Summable fun p => ‖sh a ((u.re / 2 : ℝ) : ℂ) p‖ ^ 2)
    (hb : Summable fun p => ‖sh b ((u.re / 2 : ℝ) : ℂ) p‖ ^ 2) :
    ‖pr (sh a u) (st b)‖ ≤ (nsq (sh a ((u.re / 2 : ℝ) : ℂ)) + nsq (sh b ((u.re / 2 : ℝ) : ℂ))) / 2 := by
  set y : ℂ := ((u.re / 2 : ℝ) : ℂ) with hy
  have hyre : y.re = u.re / 2 := by simp [hy]
  have hterm : ∀ p, ‖sh a u p * st b (bar p)‖ ≤ (‖sh a y p‖ ^ 2 + ‖sh b y p‖ ^ 2) / 2 := by
    intro p
    have e1 : ‖sh a u p * st b (bar p)‖ = ‖sh a y p‖ * ‖sh b y p‖ := by
      unfold st
      rw [bar_bar, norm_mul, norm_conj, norm_sh a u hu.ne', norm_sh a y (by rw [hyre]; linarith),
        norm_sh b y (by rw [hyre]; linarith), hyre]
      have hn : (0 : ℝ) ≤ nm p := Nat.cast_nonneg _
      have : (nm p : ℝ) ^ (-u.re) = (nm p : ℝ) ^ (-(u.re / 2)) * (nm p : ℝ) ^ (-(u.re / 2)) := by
        rw [← Real.rpow_add' hn (by linarith)]; ring_nf
      rw [this]; ring
    rw [e1]
    nlinarith [sq_nonneg (‖sh a y p‖ - ‖sh b y p‖)]
  have hsum : Summable fun p => (‖sh a y p‖ ^ 2 + ‖sh b y p‖ ^ 2) / 2 := (ha.add hb).div_const 2
  have hs1 : Summable fun p => ‖sh a u p * st b (bar p)‖ :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hterm hsum
  unfold pr nsq
  calc ‖∑' p, sh a u p * st b (bar p)‖ ≤ ∑' p, ‖sh a u p * st b (bar p)‖ := norm_tsum_le_tsum_norm hs1
    _ ≤ ∑' p, (‖sh a y p‖ ^ 2 + ‖sh b y p‖ ^ 2) / 2 := Summable.tsum_le_tsum hterm hs1 hsum
    _ = ((∑' p, ‖sh a y p‖ ^ 2) + ∑' p, ‖sh b y p‖ ^ 2) / 2 := by
        rw [tsum_div_const, ha.tsum_add hb]

theorem D_lower {B : Places} (a b : B.P → ℂ) (X : ℝ) (h : ‖pr a b‖ ≤ X) :
    Real.exp (-X) ≤ ‖D a b‖ := by
  unfold D
  rw [norm_exp]
  apply Real.exp_le_exp.2
  have := abs_re_le_norm (pr a b)
  have := neg_abs_le (pr a b).re
  linarith

end ArtinGaloisProofs.LowerBoundNearExceptionalZero
