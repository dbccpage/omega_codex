import Gln.GaussianModel.Cohomology.Motive.GramSchmidt
import Mathlib.Algebra.Quaternion
namespace GaussianCohomology.Motive
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Quaternion
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {E : Variety k} [E.Projective] [E.IsSmooth]

structure Square (h : CorrespondenceSpace E E R) (x : Fin 4 → CorrespondenceSpace E E R) : Prop extends IsProj h where
  trace_eq : trace h = -2
  dot_eq (i j) : x i ⬝ x j = if i = j then -1 else 0
  eq : h ⊛ h = -∑ i, x i ⊠ x i

structure Quaternions (h : CorrespondenceSpace E E R) (j : ℍ[ℝ] →ₗ[ℝ] CorrespondenceSpace E E R) : Prop where
  injective : Function.Injective j
  one : j 1 = h
  mul (p q) : j (p * q) = j p ⊚ j q
  star (q) : j (star q) = (j q)ᵀ
  onto (a) : h ⊚ a ⊚ h ∈ Set.range j

namespace Square
variable {h a b : CorrespondenceSpace E E R} {x : Fin 4 → CorrespondenceSpace E E R} (S : Square h x)
include S

theorem expand (a : CorrespondenceSpace E E R) : h ⊚ a ⊚ h = -∑ i, (x i ⬝ a) • x i := by simpa [S.symm] using congr(app $S.eq a)

theorem mem (i) : h ⊚ x i ⊚ h = x i := by simp [S.expand, S.dot_eq]

theorem sides (e : h ⊚ a ⊚ h = a) : h ⊚ a = a ∧ a ⊚ h = a := by rw [← e]; simp [S.idem, S.idem']

theorem dot_self (e : h ⊚ a ⊚ h = a) : a ⬝ a = -∑ i, (x i ⬝ a) ^ 2 := by simpa [e, sq] using congr($(S.expand a) ⬝ a)

theorem nonpos (e : h ⊚ a ⊚ h = a) : a ⬝ a ≤ 0 := by rw [S.dot_self e, neg_nonpos]; positivity

theorem definite (e : h ⊚ a ⊚ h = a) (z : a ⬝ a = 0) : a = 0 := by
  have : ∀ i, x i ⬝ a = 0 := by simpa [S.dot_self e, Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg] using z
  simpa [e, this] using S.expand a

theorem h_dot (e : h ⊚ a ⊚ h = a) : h ⬝ a = trace a := by rw [dot_eq_trace, S.symm, (S.sides e).1]

theorem add_transpose (e : h ⊚ a ⊚ h = a) : a + aᵀ + trace a • h = 0 := by
  have hh : h ⊚ h ⊚ h = h := by simp [S.idem]
  have mem' (i) : h ⊚ (x i)ᵀ ⊚ h = (x i)ᵀ := by simpa [S.symm] using congr($(S.mem i)ᵀ)
  have swap : h ⬝ hᵀ = -∑ i, x i ⬝ (x i)ᵀ := by
    simpa [tensor_def, dot_def, transpose_def] using congr(chi (pull ((Map.id _).pair ((E.snd E).pair (E.fst E))) $S.eq))
  have sq := S.dot_self hh
  rw [S.symm] at swap
  rw [S.h_dot hh, S.trace_eq] at swap sq
  let y (i) := x i + (x i)ᵀ + trace (x i) • h
  have mem (i) : h ⊚ y i ⊚ h = y i := by simp [y, S.mem, mem', hh]
  have : ∑ i, y i ⬝ y i = 0 := by
    simp only [dot_comm _ h, S.h_dot (S.mem _), Fin.sum_univ_four] at sq swap
    simp [y, dot_comm (x _) h, dot_comm (x _)ᵀ h, dot_comm (x _)ᵀ (x _), S.h_dot (S.mem _), S.h_dot (mem' _), S.h_dot hh, S.trace_eq, S.dot_eq,
      Fin.sum_univ_four]
    linarith
  have z (i) : y i = 0 := S.definite (mem i) ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => S.nonpos (mem i)).1 this i (by simp))
  have : -∑ i, (x i ⬝ a) • y i = 0 := by simp [z]
  rw [← this]; nth_rw 1 2 3 [← e]
  simp [S.expand, y, Fin.sum_univ_four]; module

theorem simple : Simple h where
  toIsProj := S.toIsProj
  definite := S.definite
  scalar {a} e t := ⟨-trace a / 2, by
    have := S.add_transpose (a := a) (by rw [← t, S.right e, t, e])
    rw [t] at this; linear_combination (norm := module) (2⁻¹ : ℝ) • this⟩

theorem exists_orth (b : CorrespondenceSpace E E R) : ∃ a, h ⊚ a ⊚ h = a ∧ aᵀ = -a ∧ a ⬝ a = -2 ∧ b ⬝ a = 0 := by
  obtain ⟨c, z, i, n⟩ := Fintype.not_linearIndependent_iff (R := ℝ) (v := fun i => (trace (x i), b ⬝ x i)) |>.1
    fun l => by simpa using l.fintype_card_le_finrank
  obtain ⟨a, e, t, o, n⟩ : ∃ a, h ⊚ a ⊚ h = a ∧ trace a = 0 ∧ b ⬝ a = 0 ∧ a ≠ 0 :=
    ⟨∑ i, c i • x i, by simp [S.mem], by simpa [Prod.fst_sum] using congr($z.1), by simpa [Prod.snd_sum] using congr($z.2),
      fun z => n (by simpa [S.dot_eq] using congr(x i ⬝ $z))⟩
  have neg := (S.nonpos e).lt_of_ne (mt (S.definite e) n)
  refine ⟨√(-2 / a ⬝ a) • a, by simp [e], ?_, ?_, by simp [o]⟩
  · rw [map_smul, eq_neg_of_add_eq_zero_right (a := a) (b := aᵀ) (by simpa [t] using S.add_transpose e), smul_neg]
  · simp [← mul_assoc, Real.mul_self_sqrt (div_nonneg_of_nonpos (show (-2 : ℝ) ≤ 0 by simp) neg.le), neg.ne]

theorem anticomm (e : h ⊚ a ⊚ h = a) (f : h ⊚ b ⊚ h = b) (s : aᵀ = -a) (t : bᵀ = -b) : a ⊚ b + b ⊚ a = (a ⬝ b) • h := by
  have := S.add_transpose (a := a ⊚ b) (by rw [comp_assoc, (S.sides f).2, ← comp_assoc, (S.sides e).1])
  simpa [dot_eq_trace, s, t, eq_neg_iff_add_eq_zero] using this

theorem quaternions : ∃ j, Quaternions h j := by
  obtain ⟨a, e, s, aa, -⟩ := S.exists_orth 0
  obtain ⟨b, f, t, bb, ab⟩ := S.exists_orth a
  have aa : a ⊚ a = -h := by linear_combination (norm := module) (2⁻¹ : ℝ) • (S.anticomm e e s s + aa • h)
  have bb : b ⊚ b = -h := by linear_combination (norm := module) (2⁻¹ : ℝ) • (S.anticomm f f t t + bb • h)
  have ba : b ⊚ a = -a ⊚ b := by linear_combination (norm := module) S.anticomm e f s t + ab • h
  have assoc {a b c : CorrespondenceSpace E E R} (e : a ⊚ b = c) (d : CorrespondenceSpace E E R) : a ⊚ b ⊚ d = c ⊚ d := by rw [← comp_assoc, e]
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ] →ₗ[ℝ] CorrespondenceSpace E E R, ∀ q, j q = q.re • h + q.imI • a + q.imJ • b + q.imK • a ⊚ b :=
    ⟨⟨⟨fun q => q.re • h + q.imI • a + q.imJ • b + q.imK • a ⊚ b, fun _ _ => by simp; module⟩, fun _ _ => by simp; module⟩, fun _ => rfl⟩
  have one : j 1 = h := by simp [hj]
  have mul (p q) : j (p * q) = j p ⊚ j q := by
    simp [hj, S.idem, S.sides e, S.sides f, aa, bb, ba, assoc aa, assoc ba, assoc (S.sides e).1]; module
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun q z => by_contra fun n => by
    simpa [n, z, one, S.trace_eq] using congr(trace $(mul q q⁻¹))
  refine ⟨j, inj, one, mul, fun q => by simp [hj, s, t, S.symm, ba], fun c => ?_⟩
  have mem (c : CorrespondenceSpace E E R) : h ⊚ c ⊚ h ∈ Submodule.span ℝ (.range x) :=
    S.expand c ▸ neg_mem ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨_, rfl⟩)
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  refine (Submodule.eq_of_le_of_finrank_le (S₁ := j.range) (S₂ := .span ℝ (.range x)) ?_ ?_).ge (mem c)
  · rintro _ ⟨q, rfl⟩; simpa [← one, ← mul] using mem (j q)
  · simpa [LinearMap.finrank_range_of_inj inj, Quaternion.finrank_eq_four, Set.finrank] using finrank_range_le_card (R := ℝ) x

end Square
end GaussianCohomology.Motive
