import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness

theorem root_bound (p : ℂ[X]) (hp : p ≠ 0) : ∃ R : ℝ, ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ R := by
  refine ⟨∑ z ∈ p.roots.toFinset, ‖z‖, fun z hz => ?_⟩
  have hm : z ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp]; exact hz
  exact Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) hm

theorem cpow_large (q : ℕ) (hq : 1 < q) (R : ℝ) : ∃ C : ℝ, ∀ s : ℂ, s.re < C → R < ‖(q : ℂ) ^ (-s)‖ := by
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  refine ⟨-(|R| + 1) / Real.log q, fun s hs => ?_⟩
  have hq0 : (0 : ℝ) < q := by positivity
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re, Real.rpow_def_of_pos hq0]
  have h1 : |R| + 1 < Real.log q * -s.re := by
    have := (lt_div_iff₀ hlq).mp (by linarith [hs] : s.re < -(|R| + 1) / Real.log q)
    nlinarith [this]
  calc R ≤ |R| := le_abs_self R
    _ < |R| + 1 := by linarith
    _ < Real.log q * -s.re := h1
    _ ≤ Real.exp (Real.log q * -s.re) := by linarith [Real.add_one_le_exp (Real.log q * -s.re)]

theorem agree_of (q : ℕ) (hq : 1 < q) (I I' : ℂ → ℂ) (ha hb ha' hb' : ℂ[X]) (hb0 : hb ≠ 0) (hb0' : hb' ≠ 0)
    (C C' : ℝ) (hI : ∀ s : ℂ, s.re < C → I s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s)))
    (hI' : ∀ s : ℂ, s.re < C' → I' s * hb'.eval ((q : ℂ) ^ (-s)) = ha'.eval ((q : ℂ) ^ (-s)))
    (polarization_condition : ha * hb' = ha' * hb) : ∃ C'' : ℝ, ∀ s : ℂ, s.re < C'' → I s = I' s := by
  obtain ⟨R, hR⟩ := root_bound hb hb0
  obtain ⟨R', hR'⟩ := root_bound hb' hb0'
  obtain ⟨C₀, hC₀⟩ := cpow_large q hq (max R R')
  refine ⟨min (min C C') C₀, fun s hs => ?_⟩
  have hsC : s.re < C := lt_of_lt_of_le hs (le_trans (min_le_left _ _) (min_le_left _ _))
  have hsC' : s.re < C' := lt_of_lt_of_le hs (le_trans (min_le_left _ _) (min_le_right _ _))
  have hs0 : s.re < C₀ := lt_of_lt_of_le hs (min_le_right _ _)
  set X : ℂ := (q : ℂ) ^ (-s)
  have hX := hC₀ s hs0
  have hbX : hb.eval X ≠ 0 := fun h => by
    have := hR X h; linarith [le_max_left R R']
  have hbX' : hb'.eval X ≠ 0 := fun h => by
    have := hR' X h; linarith [le_max_right R R']
  have e1 := hI s hsC
  have e2 := hI' s hsC'
  have e3 : ha.eval X * hb'.eval X = ha'.eval X * hb.eval X := by
    have := congrArg (Polynomial.eval X) polarization_condition
    simpa [Polynomial.eval_mul] using this
  have : I s * (hb.eval X * hb'.eval X) = I' s * (hb.eval X * hb'.eval X) := by
    calc I s * (hb.eval X * hb'.eval X) = (I s * hb.eval X) * hb'.eval X := by ring
      _ = ha.eval X * hb'.eval X := by rw [e1]
      _ = ha'.eval X * hb.eval X := e3
      _ = (I' s * hb'.eval X) * hb.eval X := by rw [e2]
      _ = I' s * (hb.eval X * hb'.eval X) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hbX hbX') this

theorem poly_zero_of (q : ℕ) (hq : 1 < q) (p : ℂ[X]) (M : ℝ)
    (h : ∀ t : ℝ, M ≤ t → p.eval ((q : ℂ) ^ (-(t : ℂ))) = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hq0 : (0 : ℝ) < q := by positivity
  have hlq : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  have hinj : Set.InjOn (fun t : ℝ => (q : ℂ) ^ (-(t : ℂ))) (Set.Ici M) := by
    intro a _ b _ hab
    have h2 := congrArg (fun z : ℂ => Real.log ‖z‖) hab
    simp only [Complex.norm_natCast_cpow_of_pos (by omega : 0 < q), Complex.neg_re, Complex.ofReal_re,
      Real.log_rpow hq0] at h2
    have : (a - b) * Real.log q = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · exact absurd h3 hlq
  refine Set.Infinite.mono ?_ ((Set.Ici_infinite M).image hinj)
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

end ArtinGaloisProofs.LocalDataUniqueness
