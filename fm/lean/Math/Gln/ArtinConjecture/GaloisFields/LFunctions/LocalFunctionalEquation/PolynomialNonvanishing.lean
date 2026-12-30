import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergIntegrals.FunctionalEquation
set_option autoImplicit false
open MeasureTheory Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalRankinSelbergIntegrals
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

theorem q_gt_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  unfold LocalCorrespondence.LF.q
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  omega

theorem qR_pos (x : LocalCorrespondence.LF) : (0 : ℝ) < x.q := by exact_mod_cast lt_trans Nat.zero_lt_one (q_gt_one x)

theorem residueCard_cast_ne_zero₁₁ (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans Nat.zero_lt_one (q_gt_one x)).ne'

theorem norm_residueCard_cpow₂ (x : LocalCorrespondence.LF) (w : ℂ) : ‖(x.q : ℂ) ^ w‖ = (x.q : ℝ) ^ w.re := by
  have : (x.q : ℂ) = ((x.q : ℝ) : ℂ) := by push_cast; rfl
  rw [this]; exact Complex.norm_cpow_eq_rpow_re_of_pos (qR_pos x) w

theorem big_ne (p : ℂ[X]) (hp : p ≠ 0) : ∃ R : ℝ, ∀ y : ℂ, R < ‖y‖ → p.eval y ≠ 0 := by
  refine ⟨∑ a ∈ p.roots.toFinset, ‖a‖, fun y hy h0 => ?_⟩
  have hm : y ∈ p.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hp).2 h0)
  have := Finset.single_le_sum (f := fun a => ‖a‖) (fun a _ => norm_nonneg a) hm
  exact absurd hy (not_lt.2 this)

theorem small_ne (p : ℂ[X]) (hp : p.coeff 0 = 1) : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℂ, ‖y‖ < δ → p.eval y ≠ 0 := by
  have hc : ContinuousAt (fun y => p.eval y) 0 := p.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc 1 one_pos
  refine ⟨δ, hδ, fun y hy h0 => ?_⟩
  have := h (x := y) (by simpa using hy)
  rw [h0, ← coeff_zero_eq_eval_zero, hp] at this
  simp at this

end ArtinGaloisProofs.LocalRankinSelbergIntegrals
