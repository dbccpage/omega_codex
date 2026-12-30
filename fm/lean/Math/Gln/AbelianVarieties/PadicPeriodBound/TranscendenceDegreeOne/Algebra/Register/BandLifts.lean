import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable (c : Rc A 𝕂 k ℛ 𝒞)
theorem rpow_le {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) : ∀ᶠ j in c.UU, (c.Q j : ℝ) ^ e (c.Q j) ≤ c.κ j ∧ (c.Q j : ℝ) ^ (2 * e (c.Q j)) ≤ c.κ j ^ 2 := by
  filter_upwards [(h.comp c.Q_top).eventually (gt_mem_nhds (show (0 : ℝ) < ((2 * c.B + 1 : ℕ) : ℝ)⁻¹ by positivity)), c.Q_le, c.κ_top.eventually_ge_atTop 2,
    c.Q_top.eventually_ge_atTop 1] with j a q p o
  have : c.Q j ≤ c.κ j ^ (2 * c.B + 1) := q.trans (((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p _)).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have t : (c.Q j : ℝ) ^ e (c.Q j) ≤ c.κ j := (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 o) a.le).trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 this) (by positivity)).trans_eq (by
      rw [Nat.cast_pow, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]))
  exact ⟨t, by rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_two]; exact pow_le_pow_left₀ (by positivity) t 2⟩
theorem card_ge {X f n i C : ℕ} {t : ℝ} (h : X ≤ C * t * n) (l : t ≤ i) (u : C * (f * i) < X) : f ≤ n := by_contra fun z => by
  have : (X : ℝ) ≤ C * i * n := h.trans (by gcongr)
  have : X ≤ C * i * n := by exact_mod_cast this
  nlinarith [Nat.mul_le_mul_left (C * i) (not_le.1 z).le]
end Rc
open Rc
theorem rKit : PartsDef31 := fun k A dg 𝒮 𝒮₁ => by
  obtain ⟨C₁, h₁⟩ := U.registerStatement_unconditional dg (2 * k) 𝒮 𝒮₁
  obtain ⟨C₂, h₂⟩ := U.curveLimit_holds 1
  filter_upwards [eventually_ge_atTop (C₁ + C₂ + 9)] with C hC 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ e₃ e₄
  subst e₁ e₂ e₃ e₄
  obtain ⟨e, t, h⟩ := h₁ (10 * c.lam + 3 * c.C)
  obtain ⟨C', pq⟩ := c.prQ
  obtain ⟨C'', pl⟩ := c.prL
  have E := c.E_pos
  have Λ := c.lam_ge
  obtain ⟨x, a, a'⟩ := h c.b c.F c.g.K c.g.hK c.g.r.win c.Q (fun j => c.Q j ^ c.lam) (c.LP 10) c.𝒬 c.𝓛 c.lg (c.a₀ ·) (c.sc 4 ·) (c.hb fun j => c.sc 4 j * c.κ j)
    (fun j => 4 * c.Q j / Real.log (c.lg j)) (fun j => 4 * (c.Q j ^ c.lam : ℕ) / Real.log (c.lg j)) ⟨c.Q_top, c.heightBound_admissible _, by
      filter_upwards [pq, c.rpow_le t, c.eventually_logScale_le₂, c.eventually_log_logScale_bounds₂, ((c.sc_Q 1 (r := 2) (i := 4) (by omega) (by omega)).const (C' * 2)).lt,
        (c.sc_Q 0 (r := 2) (i := 4) (by omega) (by omega)).lt] with j p r l g u u'
      refine ⟨p.1, (mul_le_mul_of_nonneg_left r.2 (Nat.cast_nonneg _)).trans ?_, (mul_le_mul_of_nonneg_left r.1 (Nat.cast_nonneg _)).trans
        (le_max_of_le_right (by simp)), (mul_comm _ _).trans_le (p.2.2.trans_eq (div_mul_cancel₀ _ g.1.ne').symm)⟩
      exact_mod_cast le_min (by simpa using u'.le) (card_ge (i := 2 * c.τ j) p.2.1 (by exact_mod_cast l) (lt_of_eq_of_lt (by ring) u))⟩ (by
      filter_upwards [pl, c.eventually_logScale_le₂, c.tau_le_log_and_log_lt_tau_add_one, c.eventually_log_logScale_bounds₂, c.τ_top.eventually_ge_atTop 2, (c.τ_sc (3 * c.C) (i := 4) (by omega)).lt,
        ((c.τ_Q 1).const (C'' * (2 * c.lam))).lt] with j p l l' g o u u'
      have q : 0 < c.Q j := by omega
      have o' : (2 : ℝ) ≤ c.τ j := by exact_mod_cast o
      have z : Real.log (c.Q j ^ c.lam : ℕ) = c.lam * c.lg j := by rw [Nat.cast_pow, Real.log_pow]; rfl
      refine ⟨rfl, (pow_le_pow_left₀ (by linarith [l'.1]) (show _ ≤ (c.τ j : ℝ) ^ 2 by nlinarith) _).trans ?_, ?_, Nat.cast_le.2 u.le, Nat.pow_le_pow_right q (by omega),
        (pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right q (by omega)), Nat.pow_le_pow_right q (by omega), p.1, ?_, ?_⟩
      · rw [← pow_mul, a₀, Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)
      · rw [a₀, Nat.cast_pow]; exact (pow_le_pow_left₀ (by linarith) l'.1 _).trans (pow_le_pow_right₀ (by linarith [l'.1]) (by omega))
      · refine card_ge (i := c.lam * (2 * c.τ j)) p.2.1 (by rw [z]; push_cast; gcongr) (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right q (show 2 * k + 2 + 1 ≤ _ by have := c.pos; omega)))
        exact lt_of_eq_of_lt (by ring) ((Nat.mul_lt_mul_left (pow_pos q (2 * k + 2))).2 u')
      · rw [div_mul_cancel₀ _ g.1.ne', mul_comm]
        refine le_trans (mul_le_mul_of_nonneg_right (z ▸ le_mul_of_one_le_left (by linarith [l'.1]) (Nat.one_le_cast.2 (by omega))) (Nat.cast_nonneg _)) p.2.2)
  have B : ∀ r : ℕ, Bud c.b fun j => (c.Q j + 1) ^ r * c.hb (fun j => c.sc 4 j * c.κ j) j := fun r j =>
    (c.heightBound_admissible _ j).trans (le_mul_of_one_le_left (zero_le_one.trans (Bud.nn (c.heightBound_admissible _) j)) (one_le_pow₀ (by simp)))
  refine ⟨⟨_, B, fun r l v ι i => c.g.toGlobalLocalConeSystem.mono _ _ _ (2 ^ (2 * k - 1)) (B r) (c.heightBound_admissible _) ?_, x, a, a', C₂, by omega, fun P => h₂ _ _ _ _ _ _ (c.g.r.hZ P)⟩⟩
  filter_upwards [i.wt, i.bd, c.bd_eq fun j => c.sc 4 j * c.κ j, (c.τ_sc (2 * c.h) (i := 2) (by omega)).lt, (c.sc_sc 0 (r := 1) (i := 4) (i' := 2) (by omega) (by omega)).lt,
    c.Q_top.eventually_ge_atTop 1] with j w b e u u' o
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  rw [e, w.1]
  exact_mod_cast (Nat.mul_le_mul ((Nat.pow_le_pow_right (by omega) (show r ≤ 2 * k - 1 by omega)).trans (Nat.pow_le_pow_left (show _ ≤ 2 * (v j).p.1 by omega) _))
    (max_le u.le (by simpa using u'.le))).trans_eq (by rw [mul_pow, mul_assoc])

end TranscendenceDegreeOne.E
