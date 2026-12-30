import Gln.GaussianModel.Cohomology.CommutingProjectors.Defs
import Gln.GaussianModel.Cohomology.State.Main
import Mathlib.Algebra.QuadraticDiscriminant
namespace GaussianCohomology.Spin
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {X : Variety k} [X.Projective] [X.IsSmooth] {e : CorrespondenceSpace X X R} {ε : ℝ} {x : ClassSpace X R}

structure Signed (ε : ℝ) (e : CorrespondenceSpace X X R) : Prop extends IsProj e where
  sign : ε * ε = 1
  cov : IsCov (ε • e)

def Lines (ε : ℝ) (e : CorrespondenceSpace X X R) : Prop :=
  ∃ (b : ℕ) (x : Fin b → ClassSpace X R), trace e = b ∧ (∀ i j, x i ⬝ x j = if i = j then ε else 0) ∧ e = ε • ∑ i, x i ⊠ x i

theorem app_app (p : IsProj e) (x) : app e (app e x) = app e x := by rw [← app_comp, p.idem]

theorem Signed.nonneg (h : Signed ε e) (m : app e x = x) : 0 ≤ ε * x ⬝ x := by simpa [dot_box, m] using h.cov.nonneg x

theorem Signed.sub (h : Signed ε e) (m : app e x = x) (n : x ⬝ x = ε) : Signed ε (e - ε • (x ⊠ x)) := by
  have p := h.toIsProj.sub (p := ε • (x ⊠ x)) ⟨by simp [n, smul_smul, h.sign], by simp⟩ (by simp [m])
  refine ⟨p, h.sign, ?_⟩
  convert h.cov.conj (e - ε • (x ⊠ x)) using 1
  rw [p.symm, ContinuousLinearMap.map_smul₂, map_smul, show e ⊚ (e - ε • (x ⊠ x)) = e - ε • (x ⊠ x) by simp [h.idem, m], p.idem]

theorem Signed.lines (h : Signed ε e) (m : app e x = x) (n : x ⬝ x = ε) : Lines ε (e - ε • (x ⊠ x)) → Lines ε e := by
  rintro ⟨b, y, t, o, s⟩
  have z i : y i ⬝ x = 0 := by
    have := congr($s ⬝ (x ⊠ y i))
    simp [dot_box e, m, n, o, ← mul_assoc, h.sign] at this
    have := h.sign; grind
  refine ⟨b + 1, Fin.cons x y, ?_, ?_, ?_⟩
  · simpa [n, h.sign, sub_eq_iff_eq_add] using t
  · simp [Fin.forall_fin_succ, n, o, z, dot_comm x (y _), (Fin.succ_ne_zero _).symm]
  · simp [Fin.sum_univ_succ, ← s]

variable [Infinite k] [IsHard (lin R)]

theorem exists_definite (p : IsProj e) (s : ε * ε = 1) (h : ∀ x, app e x = x → 0 ≤ ε * x ⬝ x) : ∃ C ≥ (0 : ℝ), ∀ x, app e x = x → ‖x‖ ^ 2 ≤ C * (ε * x ⬝ x) := by
  obtain ⟨C, c, dual⟩ := exists_dual X
  obtain ⟨D, d, le⟩ := exists_abs_dot_le X
  refine ⟨D * (‖app e‖ * C) * (‖app e‖ * C), by positivity, fun x m => ?_⟩
  obtain ⟨y, a, b⟩ := dual R x
  rw [← dot_def, show x ⬝ y = x ⬝ app e y by rw [← p.symm, ← app_dot, m]] at b
  have := discrim_le_zero (a := ε * app e y ⬝ app e y) (b := 2 * ε * x ⬝ app e y) (c := ε * x ⬝ x) fun t =>
    (h (x + t • app e y) (by simp [m, app_app p])).trans_eq (by simp [dot_comm (app e y) x]; ring)
  have q := h x m
  have l : ε * app e y ⬝ app e y ≤ D * (‖app e‖ * C) * (‖app e‖ * C) := by
    grw [← a, ← a, ← (app e).le_opNorm y, ← (app e).le_opNorm y, ← le]
    rcases mul_self_eq_one_iff.1 s with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  grw [b, ← l]
  rw [discrim] at this
  rcases mul_self_eq_one_iff.1 s with rfl | rfl <;> linarith

theorem Signed.exists_line (h : Signed ε e) {y} (n : app e y ≠ 0) :
    ∃ x, app e x = x ∧ x ⬝ x = ε ∧ app (e - ε • (x ⊠ x)) y = 0 ∧ ∀ z, app e z = 0 → app (e - ε • (x ⊠ x)) z = 0 := by
  obtain ⟨C, c, d⟩ := exists_definite h.toIsProj h.sign fun _ => h.nonneg
  have m := app_app h.toIsProj y
  have p := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (d _ m)) c
  obtain ⟨r, q⟩ : ∃ r : ℝ, r * r * (ε * app e y ⬝ app e y) = 1 := ⟨√_⁻¹, by rw [Real.mul_self_sqrt (inv_pos.2 p).le, inv_mul_cancel₀ p.ne']⟩
  have k z : app e y ⬝ z = app e y ⬝ app e z := by rw [app_dot, app_dot, h.symm, app_app h.toIsProj]
  have s := h.sign
  refine ⟨r • app e y, by simp [m], by simp; grind, ?_, fun z o => by simp [k z, o]⟩
  simp [k y]; match_scalars; grind

theorem Signed.trace_nonneg_of (h : Signed ε e) (l : List (ClassSpace X R)) (H : ∀ e, Signed ε e → (∀ y ∈ l, app e y = 0) → 0 ≤ trace e) : 0 ≤ trace e := by
  induction l with
  | nil => exact H e h (by simp)
  | cons y l ih =>
    refine ih fun e h z => ?_
    by_cases n : app e y = 0; · exact H e h (by simpa [n])
    obtain ⟨x, m, n, a, b⟩ := h.exists_line n
    have := H _ (h.sub m n) (List.forall_mem_cons.2 ⟨a, fun y i => b y (z y i)⟩)
    simp [n, h.sign] at this; linarith

theorem Signed.lines_of (h : Signed ε e) (t : ∀ e : CorrespondenceSpace X X R, Signed ε e → 0 ≤ trace e) (H : ∀ e : CorrespondenceSpace X X R, Signed ε e → (∀ x, app e x = 0) → e = 0) :
    Lines ε e := by
  obtain ⟨n, l⟩ := exists_nat_gt (trace e)
  induction n generalizing e with
  | zero => simpa using (t e h).trans_lt l
  | succ n ih =>
    by_cases! z : ∀ x, app e x = 0; · exact ⟨0, ![], by simp [H e h z]⟩
    obtain ⟨x, m, n, -⟩ := h.exists_line z.choose_spec
    exact h.lines m n (ih (h.sub m n) (by simpa [n, h.sign, sub_lt_iff_lt_add] using l))

end GaussianCohomology.Spin
