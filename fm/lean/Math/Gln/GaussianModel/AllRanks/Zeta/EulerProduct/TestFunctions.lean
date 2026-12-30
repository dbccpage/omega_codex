import Gln.GaussianModel.AllRanks.Zeta.EulerProductHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
variable {E : Type} [Field E] [NumberField E]
variable {a b : ℕ} {S T : Finset (Place E)} {Φ : Mat a b E → ℂ} {X Y : Mat a b E} {v : Place E}

theorem tilde_eq (Φ : Mat a b E → ℂ) (ξ) : tilde Φ ξ = transform (fun y : Fin a × Fin b → Adele E => Φ (of y.curry)) fun p => ξ p.1 p.2 := rfl

theorem Whole.mono (w : Whole S X) (l : S ⊆ T) : Whole T X := fun v o => w v (mt (l ·) o)

namespace IsUsual
variable (u : IsUsual S Φ)
include u

theorem eq_of (a : ∀ i j, arch (X i j) = arch (Y i j))
    (h : ∀ v, (∀ i j, ev v (X i j) = ev v (Y i j)) ∨ v ∉ S ∧ ((∀ i j, ‖ev v (X i j)‖ ≤ 1) ↔ ∀ i j, ‖ev v (Y i j)‖ ≤ 1)) : Φ X = Φ Y := by
  have e : Whole S X ↔ Whole S Y := forall₂_congr fun v _ => (h v).elim (fun e => by simp only [e]) And.right
  by_cases w : Whole S X
  · exact u.congr w (e.1 w) (Matrix.ext a) fun v m => Matrix.ext ((h v).resolve_right (·.1 m))
  · rw [not_not.1 (mt u.whole w), not_not.1 (mt u.whole (e.not.1 w))]

theorem mono (l : S ⊆ T) : IsUsual T Φ := ⟨fun z => (u.whole z).mono l, fun p q a e => u.eq_of (fun i j => congr($a i j)) fun v =>
  (em (v ∈ T)).imp (fun m i j => congr($(e v m) i j)) fun o => ⟨mt (l ·) o, iff_of_true (p v o) (q v o)⟩⟩

protected theorem transpose : IsUsual S fun X : Mat b a E => Φ Xᵀ := ⟨fun z v o i j => u.whole z v o j i, fun p q a e =>
  u.congr (fun v o i j => p v o j i) (fun v o i j => q v o j i) congr($aᵀ) fun v m => congr($(e v m)ᵀ)⟩

theorem const_mul (c : ℂ) : IsUsual S fun X => c * Φ X := ⟨fun z => u.whole (right_ne_zero_of_mul z), fun p q a e => congrArg _ (u.congr p q a e)⟩

theorem add {Ψ} (w : IsUsual S Ψ) : IsUsual S fun X => Φ X + Ψ X :=
  ⟨fun z => by_contra fun o => z (by rw [not_not.1 (mt u.whole o), not_not.1 (mt w.whole o), add_zero]),
    fun p q a e => congr($(u.congr p q a e) + $(w.congr p q a e))⟩

end IsUsual

theorem tilde_congr (w : ∀ X, Φ X ≠ 0 → Whole S X) (p : Whole S X) (q : Whole S Y) (r : X.map arch = Y.map arch)
    (e : ∀ v ∈ S, X.map (ev v) = Y.map (ev v)) : tilde Φ X = tilde Φ Y := by
  simp only [tilde_eq, transform, ← Matrix.ext_iff, map_apply] at *
  refine congrArg _ (funext fun y => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_))
  rw [eq_comm, ← div_eq_one, ← AddChar.map_sub_eq_div, neg_sub_neg, ← sub_dotProduct]
  refine psi_finite (by simp [dotProduct, r]) (sum_mem fun i _ => fun v => ?_)
  by_cases o : v ∈ S
  · simp [e v o]
  · rw [map_mul, Pi.sub_apply, map_sub]
    exact (norm_mul_le_of_le ((norm_sub_le_max ..).trans (max_le (p v o ..) (q v o ..))) (w _ z v o i.1 i.2)).trans (one_mul _).le

theorem eventually_whole (r : IsRapid Φ) : ∀ᶠ S in atTop, ∀ X, Φ X ≠ 0 → Whole S X := by
  obtain ⟨N, ne, h⟩ := r.support
  obtain ⟨T, e⟩ := (eventually_cofinite.1 (eventually_norm_nat E ne)).exists_finset
  filter_upwards [eventually_ge_atTop T] with S l X z v o i j
  simpa [not_not.1 ((e v).not.1 (mt (l ·) o))] using h (fun p => X p.1 p.2) z (i, j) v

theorem eventually_usual (h : IsBruhat Φ) : ∀ᶠ S in atTop, IsUsual S Φ := by
  filter_upwards [eventually_whole h.rapid, eventually_whole (bruhat_tilde (bruhat_tilde (bruhat_tilde h))).rapid] with S p q
  exact ⟨p _, fun a b c d => by simpa only [tilde_tilde (bruhat_tilde (bruhat_tilde h)), tilde_tilde h, neg_neg] using tilde_congr q a b c d⟩

end Grand.Jacquet
