import Gln.GaussianModel.AllRanks.Ample.StoppingTime
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real
open scoped RealInnerProductSpace
variable {n : ℕ}

def legendre (c : Chain n) (N : Window) (d : ℕ) (v ρ : ℝ) (a : N.Cell n) (ξ : Euc (Fin n)) : ℝ :=
  ⨅ u : Metric.closedBall (0 : Euc (Fin n)) ρ, entry c N d v (u, a) + c.zp d + ⟪ξ, u⟫ * c.z

variable {c : Chain n} {N : Window}

structure Wide (A : Atoms c N) (C d : ℕ) (h v w ρ y : ℝ) (a : N.Cell n) : Prop where
  est : Estimates c C h
  ne : a ≠ 0
  one_le : 1 ≤ v
  level : 8 * v ≤ d
  nonneg : 0 ≤ ρ
  le : 2 * ρ + 4 * v ≤ w
  early : y + (2 * C + 16) * c.z ≤ A.stop w
  spread : spread c (y + (2 * C + 16) * c.z) ≤ v

variable {A : Atoms c N} {C d : ℕ} {h v w ρ y τ η : ℝ} {a : N.Cell n} {u ξ : Euc (Fin n)}

theorem abs_inner_le (l : ‖ξ‖ * ρ ≤ 1) (hu : ‖u‖ ≤ ρ) : |⟪ξ, u⟫| ≤ 1 := by grw [abs_real_inner_le_norm, hu, l]

variable (c) in
theorem inner_mul_le (l : ‖ξ‖ * ρ ≤ 1) (hu : ‖u‖ ≤ ρ) : -c.z ≤ ⟪ξ, u⟫ * c.z ∧ ⟪ξ, u⟫ * c.z ≤ c.z := by
  grw [← abs_le, abs_mul, abs_inner_le l hu, one_mul, abs_of_nonneg c.z_nonneg]

namespace Wide
variable (H : Wide A C d h v w ρ y a)
include H

theorem le_entry (hu : ‖u‖ ≤ ρ) (l : τ ≤ y + (2 * C + 14) * c.z) (k : first A w a ≠ 0 → ‖spot A w a - u‖ ≤ 2 * v → τ ≤ A.time (first A w a)) :
    τ - C * c.z ≤ entry c N d v (u, a) + c.zp d := by
  have := H.one_le
  have := c.z_nonneg
  have := le_entry_first A H.est (d := d) (by rintro rfl; have := H.level; push_cast at this; linarith) (by linarith) H.ne (by linarith [H.le]) (by linarith [H.early]) k
  rwa [cap_eq (by linarith) ((spread_mono c (by linarith)).trans H.spread)] at this

theorem le_term (hξ : ‖ξ‖ * ρ ≤ 1) (l : τ ≤ y + (2 * C + 14) * c.z) (k : first A w a ≠ 0 → ‖spot A w a‖ ≤ ρ + 2 * v → τ ≤ A.time (first A w a))
    (u : Metric.closedBall (0 : Euc (Fin n)) ρ) : τ - (C + 1) * c.z ≤ entry c N d v (u, a) + c.zp d + ⟪ξ, u⟫ * c.z := by
  have hu := mem_closedBall_zero_iff.1 u.2
  linarith [(inner_mul_le c hξ hu).1, H.le_entry hu l fun ne _ => k ne (by linarith [norm_sub_norm_le (spot A w a) u])]

theorem isGLB (hξ : ‖ξ‖ * ρ ≤ 1) :
    IsGLB (Set.range fun u : Metric.closedBall (0 : Euc (Fin n)) ρ => entry c N d v (u, a) + c.zp d + ⟪ξ, u⟫ * c.z) (legendre c N d v ρ a ξ) :=
  have : Nonempty (Metric.closedBall (0 : Euc (Fin n)) ρ) := ⟨0, by simpa using H.nonneg⟩
  isGLB_ciInf ⟨_, Set.forall_mem_range.2 (H.le_term hξ (min_le_left ..) fun _ _ => min_le_right ..)⟩

theorem le_legendre (hξ : ‖ξ‖ * ρ ≤ 1) (l : τ ≤ y + (2 * C + 14) * c.z) (k : first A w a ≠ 0 → ‖spot A w a‖ ≤ ρ + 2 * v → τ ≤ A.time (first A w a)) :
    τ - (C + 1) * c.z ≤ legendre c N d v ρ a ξ := (H.isGLB hξ).2 (Set.forall_mem_range.2 (H.le_term hξ l k))

variable (pos : 0 < c.z) (hη : C * √(v / d) * h ≤ η) (ne : first A w a ≠ 0) (time : A.time (first A w a) ≤ y + (C + 5) * c.z)
include pos hη ne time

theorem legendre_le (hξ : ‖ξ‖ * ρ ≤ 1) (hu : ‖spot A w a‖ ≤ ρ) :
    legendre c N d v ρ a ξ ≤ single c v (A.time (first A w a)) + η + ⟪ξ, spot A w a⟫ * c.z := by
  obtain ⟨E, -, v1, lv, _, _, _, s⟩ := id H
  have := mul_nonneg C.cast_nonneg pos.le
  have e := E.entry_le_single A pos v1 lv ne ((spread_mono c (by linarith)).trans s)
    fun b ne m => ((A.le_stop (w := w) (by linarith)).1 (by linarith)).2.2 b ne ⟨m.1, m.2.trans (by linarith)⟩
  rw [addr_first A ne] at e
  linarith [(H.isGLB hξ).1 ⟨⟨_, mem_closedBall_zero_iff.2 hu⟩, rfl⟩, atom_zp_eq_zero_of_z_pos pos d]

theorem even (l : η ≤ c.z) (hξ : ‖ξ‖ * ρ ≤ 1) (hu : ‖spot A w a‖ + 2 * v ≤ ρ) : single c v (A.time (first A w a)) - η ≤ legendre c N d v ρ a 0 ∧
    legendre c N d v ρ a (-ξ) + 2 * (⟪ξ, spot A w a⟫ * c.z) - η ≤ legendre c N d v ρ a ξ := by
  obtain ⟨E, -, v1, lv, _, _, _, s⟩ := id H
  have := mul_nonneg C.cast_nonneg pos.le
  have := atom_zp_eq_zero_of_z_pos pos d
  have := E.single_le (w := v) (τ := A.time (first A w a)) (by linarith)
  have : 0 ≤ η := le_trans (by have := E.pos; positivity) hη
  have hξ' : ‖-ξ‖ * ρ ≤ 1 := by simpa
  have K (u : Metric.closedBall (0 : Euc (Fin n)) ρ) : y + (C + 13) * c.z ≤ entry c N d v (u, a) ∨
      single c v (A.time (first A w a)) - η ≤ entry c N d v (u, a) ∧
      legendre c N d v ρ a (-ξ) + 2 * (⟪ξ, spot A w a⟫ * c.z) - η ≤ entry c N d v (u, a) + ⟪ξ, u⟫ * c.z := by
    refine (le_or_gt _ _).imp_right fun lt => ?_
    have near : ‖u.1 - spot A w a‖ ≤ 2 * v := by
      rw [norm_sub_rev]; by_contra k
      linarith [H.le_entry (mem_closedBall_zero_iff.1 u.2) le_rfl fun _ h => absurd h k]
    have t : A.time (first A w a) ≤ y + (2 * C + 14) * c.z := by linarith
    have s : Entry.spread c (y + (2 * C + 14) * c.z) ≤ v := (spread_mono c (by linarith)).trans s
    have m : A.Misses (y + (2 * C + 14) * c.z + c.z) (‖u.1 - spot A w a‖ + 2 * v) 0 :=
      fun b ne m => ((A.le_stop (w := w) (by linarith)).1 (by linarith)).2.2 b ne ⟨m.1, m.2.trans (by linarith)⟩
    have e := E.entry_even A _ pos v1 lv ne t s m
    have f := E.single_le_entry A _ pos v1 lv ne t s m
    simp only [addr_first A ne, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, add_sub_cancel, min_le_iff] at e f
    have g := (H.isGLB hξ').1 ⟨⟨spot A w a - (u.1 - spot A w a), mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith))⟩, rfl⟩
    simp only [inner_neg_left, inner_sub_right] at g
    exact ⟨by rcases f with f | f <;> linarith, by rcases e with e | e <;> linarith⟩
  refine ⟨(H.isGLB (by simp)).2 (Set.forall_mem_range.2 fun u => ?_), (H.isGLB hξ).2 (Set.forall_mem_range.2 fun u => ?_)⟩
  · rw [inner_zero_left]; obtain k | ⟨k, -⟩ := K u <;> linarith
  obtain k | ⟨-, k⟩ := K u
  · have g := H.legendre_le pos hη ne time hξ' (by linarith)
    rw [inner_neg_left] at g
    linarith [(inner_mul_le c hξ (mem_closedBall_zero_iff.1 u.2)).1, (inner_mul_le c hξ (u := spot A w a) (by linarith)).2]
  · linarith
end Wide

variable (n) in
def Extrapolates (M ε : ℝ) : Prop := ∃ (m : ℕ) (a s : Fin m → ℝ) (c₀ : ℝ), m ≤ M ∧ |c₀| ≤ M ∧ ∑ k, a k = 1 ∧ (∀ k, |a k| ≤ M ∧ 1 ≤ s k ∧ s k ≤ M) ∧
  ∀ (c : Chain n) (w τ), 0 < w → spread c τ ≤ w → |∑ k, a k * single c (s k * w) τ - τ - c₀ * c.z| ≤ M * (ε * c.z)
end Grand.Ample.Inner
