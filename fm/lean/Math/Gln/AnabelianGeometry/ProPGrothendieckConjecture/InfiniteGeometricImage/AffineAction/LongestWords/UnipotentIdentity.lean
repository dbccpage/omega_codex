import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09

noncomputable section
namespace ProPGrothendieck.SO.A
open Module ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {S N : End k V} {L c : k}
theorem pow_sub_mul_eq_mul_pow_sub_of_commutator (cm : N * S - S * N = L • N) (a : k) (m : ℕ) : (S - (a - L) • 1) ^ m * N = N * (S - a • 1) ^ m := by
  have e : (S - (a - L) • 1) * N = N * (S - a • 1) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_smul]
    linear_combination (norm := abel) -cm
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, e, ← mul_assoc, ih, mul_assoc, ← pow_succ]
theorem sub_smul_pow_mul_pow_of_commutator (cm : N * S - S * N = L • N) (a : k) (r m : ℕ) : (S - (a - r * L) • 1) ^ m * N ^ r = N ^ r * (S - a • 1) ^ m := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', ← mul_assoc, show a - ((r + 1 : ℕ) : k) * L = a - r * L - L by push_cast; ring, pow_sub_mul_eq_mul_pow_sub_of_commutator cm, mul_assoc, ih, mul_assoc]
theorem bilin_pow_left_of_skew_adjoint {ω : LinearMap.BilinForm k V} (hN : ∀ u v, ω (N u) v + ω u (N v) = 0) (r : ℕ) : ∀ x y, ω ((N ^ r) x) y = (-1) ^ r * ω x ((N ^ r) y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro x y
    rw [pow_succ, End.mul_apply, ih, eq_neg_of_add_eq_zero_left (hN x _), ← End.mul_apply, ← pow_succ', pow_succ]
    ring
theorem exists_dual_bottoms_longest_blocks [IsAlgClosed k] [FiniteDimensional k V] {ω : LinearMap.BilinForm k V} (nd : ω.Nondegenerate) (hN : ∀ u v, ω (N u) v + ω u (N v) = 0) (hS : ∀ u v, ω (S u) v + ω u (S v) = c * ω u v)
    (cm : N * S - S * N = L • N) {r : ℕ} (h0 : N ^ r ≠ 0) : ∃ (x y : V) (a b : k) (m : ℕ), (N ^ r) x ≠ 0 ∧ (N ^ r) y ≠ 0 ∧ ((S - a • 1) ^ m) ((N ^ r) x) = 0 ∧ ((S - b • 1) ^ m) ((N ^ r) y) = 0 ∧ a + b + r * L = c := by
  obtain ⟨a0, x, hx, x0⟩ : ∃ a0 x, x ∈ S.maxGenEigenspace a0 ∧ (N ^ r) x ≠ 0 := by
    by_contra! h
    exact h0 (LinearMap.ext fun v => ((End.iSup_maxGenEigenspace_eq_top S).ge.trans (iSup_le (a := LinearMap.ker (N ^ r)) fun a u m => h a u m)) trivial)
  obtain ⟨b0, y, hy, y0⟩ : ∃ b0 y, y ∈ S.maxGenEigenspace b0 ∧ ω ((N ^ r) x) y ≠ 0 := by
    by_contra! h
    exact x0 (nd.1 _ fun v => ((End.iSup_maxGenEigenspace_eq_top S).ge.trans (iSup_le (a := LinearMap.ker (ω ((N ^ r) x))) fun a u m => h a u m)) trivial)
  obtain ⟨m1, e1⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
  obtain ⟨m2, e2⟩ := (End.mem_maxGenEigenspace _ _ _).1 hy
  have f : ∀ (a : k) (z : V) (m : ℕ), ((S - a • 1) ^ m) z = 0 → ((S - (a - r * L) • 1) ^ (m1 + m2)) ((N ^ r) z) = 0 ∨ m1 + m2 < m := fun a z m e => by
    rcases lt_or_ge (m1 + m2) m with l | l
    · exact .inr l
    · exact .inl ((LinearMap.congr_fun (sub_smul_pow_mul_pow_of_commutator cm a r (m1 + m2)) z).trans (by rw [End.mul_apply, End.pow_map_zero_of_le l e, map_zero]))
  have f1 := (f a0 x m1 e1).resolve_right (by omega)
  have f2 := (f b0 y m2 e2).resolve_right (by omega)
  refine ⟨x, y, _, _, _, x0, fun o => y0 (by rw [bilin_pow_left_of_skew_adjoint hN, o, map_zero, mul_zero]), f1, f2, ?_⟩
  have := not_not.1 (mt (bilinear_eq_zero_of_mem_maxGenEigenspace hS ((End.mem_maxGenEigenspace _ _ _).2 ⟨_, f1⟩) hy) y0)
  linear_combination this
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {k : MulAut Y.Q} {N : End ℂ_[p] (Y.Q → ℂ_[p])}
theorem log_nilpotent_of_Lg (h : IsUnipotentLogarithm O k N) : ∃ j, EqOnHomology O (N ^ j) 0 := by
  obtain ⟨m, e, rfl⟩ := h
  refine ⟨m, fun l o => ?_⟩
  have g : ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb k - 1) ^ (i + 1) = (∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb k - 1) ^ i) * (pb k - 1) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, pow_succ]
  rw [g, (Commute.sum_left _ _ _ fun i _ => (Commute.pow_self (pb k - 1) i).smul_left _).mul_pow, End.mul_apply, e l o]
  simp
theorem eqOnHomology_one_of_log_eq_zero (h : IsUnipotentLogarithm O k N) (z : EqOnHomology O N 0) : EqOnHomology O (pb k) 1 := by
  obtain ⟨m, e, rfl⟩ := h
  classical
  have ex : ∃ j : ℕ, ∀ l, IsZeroExtendedHom O l → ((pb k - 1) ^ j) l = 0 := ⟨m, e⟩
  have mn := fun j => Nat.find_min (m := j) ex
  have sp := Nat.find_spec ex
  have le : Nat.find ex ≤ m := Nat.find_min' ex e
  generalize Nat.find ex = j at mn sp le
  have fin : ∀ l, IsZeroExtendedHom O l → (pb k - 1) l = 0 → pb k l = (1 : End ℂ_[p] (Y.Q → ℂ_[p])) l := fun l _ q => sub_eq_zero.1 q
  match j, mn, sp, le with
  | 0, _, sp, _ => exact fun l o => fin l o (by rw [show l = 0 from sp l o, map_zero])
  | 1, _, sp, _ => exact fun l o => fin l o (by simpa using sp l o)
  | j + 2, mn, sp, le =>
    refine (mn (j + 1) (by omega) fun l o => ?_).elim
    have t := congrArg (⇑((pb k - 1) ^ j)) (z l o)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, LinearMap.zero_apply, map_zero] at t
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun i _ i0 => by
      rw [← End.mul_apply, ← pow_add, End.pow_map_zero_of_le (by omega) (sp l o), smul_zero]] at t
    rw [← End.mul_apply, ← pow_add] at t
    simpa using t
end ProPGrothendieck.SO.A
