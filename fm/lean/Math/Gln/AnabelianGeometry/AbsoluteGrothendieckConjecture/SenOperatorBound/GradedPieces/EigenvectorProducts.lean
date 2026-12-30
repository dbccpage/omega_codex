import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.EigenvectorSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.Main
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ} (Θ : W0 R 4 → W0 R 4 → ℂ_[p])
open Submodule

theorem commute_tt_senFallingFactorialFour : Commute (tt p Θ) (SenFallingFactorialFour p Θ) := by
  have h := Commute.refl (tt p Θ)
  unfold SenFallingFactorialFour
  exact ((h.mul_right (h.sub_right (Commute.one_right _))).mul_right
    (h.sub_right (Commute.ofNat_right _ 2))).mul_right (h.sub_right (Commute.ofNat_right _ 3))

theorem gr_eig (hD : IsDer p Θ) (n : ℕ) :
    ∀ x ∈ eigenvectorProducts p Θ n, ∃ k : ℕ, k ≤ n ∧ Low p (n + 2) (tt p Θ x - (k : ℂ_[p]) • x) := by
  induction n with
  | zero =>
    rintro x rfl
    refine ⟨0, le_rfl, ?_⟩
    rw [gr_tt_one p Θ hD, Nat.cast_zero, zero_smul, sub_zero]
    exact (seriesOfLengthGe p 2).zero_mem
  | succ n ih =>
    rintro x ⟨z, ⟨e, he⟩, x', hx', rfl⟩
    obtain ⟨k, hk, hlow⟩ := ih x' hx'
    have key : tt p Θ (truncMul z x') - (e + k) • truncMul z x' =
        truncMul (tt p Θ z - e • z) x' + truncMul z (tt p Θ x' - (k : ℂ_[p]) • x') := by
      rw [hD.1, sub_truncMul, truncMul_sub, smul_truncMul, truncMul_smul, add_smul]; abel
    have hl : Low p (n + 1 + 2) (tt p Θ (truncMul z x') - (e + k) • truncMul z x') := by
      rw [key]
      exact gr_low_add p _ _ (gr_low_mono p (by omega) _ (gr_low_mul p _ _ he.2.2 (low_of_mem_eigenvectorProducts p Θ n x' hx')))
        (gr_low_mono p (by omega) _ (gr_low_mul p _ _ he.2.1 hlow))
    rcases he.1 with rfl | rfl
    · exact ⟨k, by omega, by rw [zero_add] at hl; exact hl⟩
    · exact ⟨k + 1, by omega, by rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℂ_[p]) 1]; exact hl⟩

theorem gr_step (hD : IsDer p Θ) {D : ℕ} {f : Module.End ℂ_[p] (W0 R 4 → ℂ_[p])} {a : ℂ_[p]}
    (hf : ∀ v, f v = tt p Θ v - a • v) {x y : W0 R 4 → ℂ_[p]} {c α : ℂ_[p]}
    (hx : Low p D (tt p Θ x - c • x)) (hy : Low p D (y - α • x)) :
    Low p D (f y - (α * (c - a)) • x) := by
  have e : f y - (α * (c - a)) • x =
      (tt p Θ (y - α • x) - a • (y - α • x)) + α • (tt p Θ x - c • x) := by
    rw [hf, map_sub, map_smul]; module
  rw [e]
  have h1 : Low p D (tt p Θ (y - α • x)) := gr_low_tt p Θ hD D _ hy
  exact (seriesOfLengthGe p D).add_mem ((seriesOfLengthGe p D).sub_mem h1 ((seriesOfLengthGe p D).smul_mem a hy))
    ((seriesOfLengthGe p D).smul_mem α hx)

theorem low_senFallingFactorialFour_sub_smul (hD : IsDer p Θ) {D : ℕ} {x y : W0 R 4 → ℂ_[p]} {c α : ℂ_[p]}
    (hx : Low p D (tt p Θ x - c • x)) (hy : Low p D (y - α • x)) :
    Low p D (SenFallingFactorialFour p Θ y - (α * (c - 3) * (c - 2) * (c - 1) * (c - 0)) • x) := by
  have h3 := gr_step p Θ hD (f := tt p Θ - 3) (a := 3) (fun v => by ext w; simp) hx hy
  have h2 := gr_step p Θ hD (f := tt p Θ - 2) (a := 2) (fun v => by ext w; simp) hx h3
  have h1 := gr_step p Θ hD (f := tt p Θ - 1) (a := 1) (fun v => by ext w; simp) hx h2
  have h := gr_step p Θ hD (f := tt p Θ) (a := 0) (fun v => by simp) hx h1
  exact h

theorem low_fallingFactorialFour_of_mem_eigenvectorProducts (hD : IsDer p Θ) (n : ℕ) (hn : n ≤ 3) :
    ∀ x ∈ eigenvectorProducts p Θ n, Low p (n + 2) (SenFallingFactorialFour p Θ x) := by
  intro x hx
  obtain ⟨k, hk, hl⟩ := gr_eig p Θ hD n x hx
  have h := low_senFallingFactorialFour_sub_smul p Θ hD hl (y := x) (α := 1) (by rw [one_smul, sub_self]; exact (seriesOfLengthGe p _).zero_mem)
  have hk3 : k ≤ 3 := by omega
  have hc : (1 * ((k : ℂ_[p]) - 3) * ((k : ℂ_[p]) - 2) * ((k : ℂ_[p]) - 1) * ((k : ℂ_[p]) - 0)) = 0 := by
    interval_cases k <;> norm_num
  rwa [hc, zero_smul, sub_zero] at h

theorem low_fallingFactorialFive_of_mem_eigenvectorProducts (hD : IsDer p Θ) (n : ℕ) (hn : n ≤ 4) :
    ∀ x ∈ eigenvectorProducts p Θ n, Low p (n + 2) ((SenFallingFactorialFour p Θ * (tt p Θ - 4)) x) := by
  intro x hx
  obtain ⟨k, hk, hl⟩ := gr_eig p Θ hD n x hx
  have h4 := gr_step p Θ hD (f := tt p Θ - 4) (a := 4) (fun v => by ext w; simp) hl (y := x) (α := 1)
    (by rw [one_smul, sub_self]; exact (seriesOfLengthGe p _).zero_mem)
  have h := low_senFallingFactorialFour_sub_smul p Θ hD hl h4
  have hk4 : k ≤ 4 := by omega
  have hc : (1 * ((k : ℂ_[p]) - 4) * ((k : ℂ_[p]) - 3) * ((k : ℂ_[p]) - 2) * ((k : ℂ_[p]) - 1) *
      ((k : ℂ_[p]) - 0)) = 0 := by
    interval_cases k <;> norm_num
  rw [hc, zero_smul, sub_zero] at h
  exact h

end
end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
