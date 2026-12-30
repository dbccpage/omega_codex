import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.GradedConnection

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open Matrix
variable {K : Type} [CommRing K] {ι κ α β γ : Type}

def matrixDivisibleBy (s : K) (M : Matrix α β K) : Prop := ∃ Z, M = s • Z
variable {s : K}
theorem matrixDivisibleBy.add {M N : Matrix α β K} (h : matrixDivisibleBy s M) (h' : matrixDivisibleBy s N) : matrixDivisibleBy s (M + N) := by
  obtain ⟨Z, rfl⟩ := h; obtain ⟨Z', rfl⟩ := h'; exact ⟨Z + Z', (smul_add _ _ _).symm⟩
theorem matrixDivisibleBy.sub {M N : Matrix α β K} (h : matrixDivisibleBy s M) (h' : matrixDivisibleBy s N) : matrixDivisibleBy s (M - N) := by
  obtain ⟨Z, rfl⟩ := h; obtain ⟨Z', rfl⟩ := h'; exact ⟨Z - Z', (smul_sub _ _ _).symm⟩
theorem matrixDivisibleBy.sm (M : Matrix α β K) : matrixDivisibleBy s (s • M) := ⟨M, rfl⟩
theorem matrixDivisibleBy.ml [Fintype α] {M : Matrix α β K} (h : matrixDivisibleBy s M) (N : Matrix γ α K) : matrixDivisibleBy s (N * M) := by
  obtain ⟨Z, rfl⟩ := h; exact ⟨N * Z, Matrix.mul_smul _ _ _⟩
theorem matrixDivisibleBy.mr [Fintype β] {M : Matrix α β K} (h : matrixDivisibleBy s M) (N : Matrix β γ K) : matrixDivisibleBy s (M * N) := by
  obtain ⟨Z, rfl⟩ := h; exact ⟨Z * N, Matrix.smul_mul _ _ _⟩
theorem mapMatrix_mk_eq_zero_iff_matrixDivisibleBy [Fintype α] [DecidableEq α] (M : Matrix α α K) :
    (Ideal.Quotient.mk (Ideal.span {s})).mapMatrix M = 0 ↔ matrixDivisibleBy s M := by
  constructor
  · intro h
    have : ∀ i j, ∃ z, M i j = s * z := fun i j => by
      have := congrFun (congrFun h i) j
      exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
    choose z hz using this
    exact ⟨Matrix.of z, Matrix.ext hz⟩
  · rintro ⟨Z, rfl⟩
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨Z i j, rfl⟩)

theorem matrix_smul_left_cancel (hs : ∀ x, s * x = 0 → x = 0) {M N : Matrix α β K} (h : s • M = s • N) : M = N := by
  ext i j
  refine sub_eq_zero.1 (hs _ ?_)
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  rw [mul_sub, this, sub_self]

theorem matrix_map_derivation_mul (D : K →+ K) (hD : ∀ a b, D (a * b) = D a * b + a * D b) [Fintype β] (M : Matrix α β K)
    (N : Matrix β γ K) : (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hD, Matrix.add_apply, Finset.sum_add_distrib]
theorem matrix_map_derivation_smul (D : K →+ K) (hD : ∀ a b, D (a * b) = D a * b + a * D b) (u : K) (M : Matrix α β K) :
    (u • M).map D = D u • M + u • M.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hD, Matrix.add_apply]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure lineProjectorData (s : K) (D : K →+ K) (T : Matrix ι ι K) (d : Matrix Unit ι K) (W : Matrix ι κ K) (x : κ → K) : Prop where
  hs : ∀ x, s * x = 0 → x = 0
  hD : ∀ a b, D (a * b) = D a * b + a * D b
  Ds : D s = 1
  dW : d * W = 0
  dT : d * T = s • d.map D
  thW : s • W.map D + T * W = W + s • (W * diagonal x)
  ex : ∃ (u : K) (y ys : Matrix ι Unit K) (Λ Λ2 : Matrix κ ι K), d * y = (1 - u) • 1 ∧ d * ys = s • 1 ∧
    matrixDivisibleBy s (u • d) ∧ Λ2 * W = s • 1 ∧ matrixDivisibleBy s (W - W * Λ * W) ∧
    ∀ M : Matrix ι ι K, matrixDivisibleBy s (d * M) → matrixDivisibleBy s ((1 - W * Λ) * ((T * T - T) * M))

theorem exists_two_projectors_matrixDivisibleBy {D : K →+ K} {T : Matrix ι ι K} {d : Matrix Unit ι K} {W : Matrix ι κ K} {x : κ → K}
    (H : lineProjectorData s D T d W x) : ∃ (a Q : Matrix ι ι K) (ys z : Matrix ι Unit K) (Λ Λ2 Y : Matrix κ ι K),
    pjO a (1 - a - Q) Q ∧ d * Q = d ∧ s • Q = z * d ∧ d * ys = s • 1 ∧ a * W = W ∧ s • a = W * Λ2 * a ∧
    Λ2 * W = s • 1 ∧ s • a.map D + T * a = W * Y ∧ matrixDivisibleBy s (Q * (T * T - T)) ∧
    ∀ M : Matrix ι ι K, matrixDivisibleBy s (d * M) → matrixDivisibleBy s ((1 - W * Λ) * ((T * T - T) * M)) := by
  obtain ⟨hs, hD, Ds, dW, dT, thW, u, y, ys, Λ, Λ2, dy, dys, ⟨dh, hdh⟩, hΛ2, ⟨Kk, hK⟩, fib⟩ := H
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = y * d + ys * dh := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π, π = W * Λ + Kk * Λ2 := ⟨_, rfl⟩
  have dQ : d * Q = d := by
    rw [hQ, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dy, dys, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.one_mul, ← hdh, ← add_smul, sub_add_cancel, one_smul]
  have sQ : s • Q = (s • y + u • ys) * d := by
    rw [hQ, smul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul ys, ← hdh, Matrix.mul_smul]
  have kQ : ∀ {γ : Type} (M : Matrix ι γ K), d * M = 0 → Q * M = 0 := fun M hM => matrix_smul_left_cancel hs (by
    rw [← Matrix.smul_mul, sQ, Matrix.mul_assoc, hM, Matrix.mul_zero, smul_zero])
  have πW : π * W = W := by
    rw [hπ, Matrix.add_mul, Matrix.mul_assoc Kk, hΛ2, Matrix.mul_smul, Matrix.mul_one, ← hK, add_sub_cancel]
  obtain ⟨A0, sπ⟩ : ∃ A0 : Matrix κ ι K, s • π = W * A0 := ⟨s • Λ + (1 - Λ * W) * Λ2, by
    rw [hπ, smul_add, ← Matrix.smul_mul s Kk, ← hK, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc W Λ W]⟩
  have QW := kQ W dW
  have QQ : Q * Q = Q := by
    have := kQ (1 - Q) (by rw [Matrix.mul_sub, dQ, Matrix.mul_one, sub_self])
    rw [mul_sub, mul_one] at this; exact (sub_eq_zero.1 this).symm
  obtain ⟨a, ha⟩ : ∃ a, a = π * (1 - Q) := ⟨_, rfl⟩
  have aW : a * W = W := by rw [ha, Matrix.mul_assoc, Matrix.sub_mul, QW, Matrix.one_mul, sub_zero, πW]
  obtain ⟨A1, sa⟩ : ∃ A1 : Matrix κ ι K, s • a = W * A1 := ⟨A0 * (1 - Q), by rw [ha, ← Matrix.smul_mul, sπ, Matrix.mul_assoc]⟩
  have aa : a * a = a := matrix_smul_left_cancel hs (by rw [← Matrix.mul_smul, sa, ← Matrix.mul_assoc, aW])
  have Qa : Q * a = 0 := matrix_smul_left_cancel hs (by rw [← Matrix.mul_smul, sa, ← Matrix.mul_assoc, QW, Matrix.zero_mul, smul_zero])
  have aQ : a * Q = 0 := by rw [ha, mul_assoc, sub_mul, QQ, one_mul, sub_self, mul_zero]
  have hA1 : Λ2 * a = A1 := matrix_smul_left_cancel hs (by
    rw [← Matrix.mul_smul, sa, ← Matrix.mul_assoc, hΛ2, Matrix.smul_mul, Matrix.one_mul])
  refine ⟨a, Q, ys, _, Λ, Λ2, diagonal x * A1 + A1.map D, ?_, dQ, sQ, dys, aW, by rw [Matrix.mul_assoc, hA1, sa], hΛ2,
    matrix_smul_left_cancel hs ?_, ?_, fib⟩
  · refine ⟨by abel, aa, ?_, aQ, ?_, ?_, ?_, Qa, ?_, QQ⟩ <;>
      simp only [mul_sub, sub_mul, mul_one, one_mul, aa, aQ, Qa, QQ] <;> abel
  · have e1 := congrArg (fun M => s • M.map D) sa
    simp only [matrix_map_derivation_smul D hD, matrix_map_derivation_mul D hD, Ds, one_smul, smul_add] at e1
    have e2 := congrArg (· * A1) thW
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, ← sa, Matrix.mul_smul] at e2
    rw [smul_add, Matrix.mul_add, smul_add, eq_sub_of_add_eq' e1, eq_sub_of_add_eq' e2]
    abel
  · have e1 : dh * T = u • d.map D := matrix_smul_left_cancel hs (by
      rw [← Matrix.smul_mul, ← hdh, Matrix.smul_mul, dT, smul_comm])
    have e2 := congrArg (fun M => M.map D * T) hdh
    simp only [matrix_map_derivation_smul D hD, Ds, one_smul, Matrix.add_mul, Matrix.smul_mul, e1, dT] at e2
    have e3 : Q * T = s • (y * d.map D) + ys * (u • d.map D) := by
      rw [hQ, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, dT, e1, Matrix.mul_smul]
    have e4 : Q * (T * T - T) = s • (y * d.map D * T - y * d.map D) +
        ys * (s • (dh.map D * T) - s • D u • d.map D) := by
      rw [mul_sub, ← mul_assoc, e3, Matrix.add_mul, Matrix.mul_assoc ys, Matrix.smul_mul, Matrix.smul_mul,
        eq_sub_of_add_eq' e2, smul_comm (D u) s]
      simp only [Matrix.mul_sub, Matrix.mul_add, smul_sub]
      abel
    rw [e4]
    exact (matrixDivisibleBy.sm _).add (((matrixDivisibleBy.sm _).sub (matrixDivisibleBy.sm _)).ml _)

end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
