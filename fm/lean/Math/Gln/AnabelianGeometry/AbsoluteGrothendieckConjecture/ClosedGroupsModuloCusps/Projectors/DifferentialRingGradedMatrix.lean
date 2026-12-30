import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.DifferentialRingProjectors

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open Matrix
variable {K : Type} [CommRing K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure gradedMatrixProjector (s : K) (D : K →+ K) (T : Matrix ι ι K) (d : Matrix Unit ι K) (W : Matrix ι κ K)
    (T' e : Matrix ι ι K) : Prop where
  val : matrixDivisibleBy s (T' - (3 * T ^ 2 - 2 * T ^ 3))
  MulRightEq : T' * W = T * W
  eW : e * W = 0
  ker : ∃ (Q : Matrix ι ι K) (z : Matrix ι Unit K) (A A' : Matrix κ ι K), s • Q = z * d ∧
    (T' - T) * (1 - Q) = W * A ∧ s • ((1 - e) * (1 - Q)) = W * A'
  dT : d * T' = d * T
  de : d * e = 0
  ee : e * e = e
  eT : e * T' = s • e.map D + T' * e
  bq : matrixDivisibleBy s ((1 - T') * T')
  rest : ∃ (w0 : Matrix ι Unit K) (A A' : Matrix κ ι K) (b b' : Matrix Unit ι K), s • w0.map D + T' * w0 = w0 ∧
    d * w0 = s • 1 ∧ e * w0 = 0 ∧ (1 - e) * T' = W * A + w0 * b ∧ s • (1 - e) = W * A' + w0 * b'

theorem exists_gradedMatrixProjector {s : K} {D : K →+ K} {T : Matrix ι ι K} {d : Matrix Unit ι K} {W : Matrix ι κ K} {x : κ → K}
    (H : lineProjectorData s D T d W x) : ∃ T' e, gradedMatrixProjector s D T d W T' e := by
  obtain ⟨a, Q, ys, z, Λ, Λ2, Y, o, dQ, sQ, dys, aW, sa, hΛ2, tha, k3, fib⟩ := exists_two_projectors_matrixDivisibleBy H
  obtain ⟨hs, hD, Ds, dW, dT, thW, -⟩ := H
  have D1 : D 1 = 0 := by have := hD 1 1; simpa using this
  have kQ : ∀ {γ : Type} (M : Matrix ι γ K), d * M = 0 → Q * M = 0 := fun M hM => matrix_smul_left_cancel hs (by
    rw [← Matrix.smul_mul, sQ, Matrix.mul_assoc, hM, Matrix.mul_zero, smul_zero])
  have auxiliaryDerivationDatum : ∀ {γ : Type} (M : Matrix ι γ K), d * (s • M.map D + T * M) = s • (d * M).map D := fun M => by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, dT, matrix_map_derivation_mul D hD, Matrix.mul_smul, Matrix.smul_mul, smul_add, add_comm]
  have d1Q : d * (1 - Q) = 0 := by rw [Matrix.mul_sub, dQ, Matrix.mul_one, sub_self]
  have QW := kQ W dW
  have TW : matrixDivisibleBy s ((T - 1) * W) := ⟨W * diagonal x - W.map D, by
    rw [Matrix.sub_mul, Matrix.one_mul, eq_sub_of_add_eq' thW, smul_sub]; abel⟩
  have Ta : T * a = W * Y - s • a.map D := eq_sub_of_add_eq' tha
  have fib' : ∀ M : Matrix ι ι K, matrixDivisibleBy s (d * M) → matrixDivisibleBy s ((T * T - T) * M - W * (Λ * ((T * T - T) * M))) :=
    fun M hM => by have := fib M hM; rwa [sub_mul, one_mul, Matrix.mul_assoc] at this
  have k4 : matrixDivisibleBy s ((T * T - T) * (T * T - T)) := by
    have h1 := ((fib' T ⟨_, dT⟩).ml (T - 1)).add (TW.mr (Λ * ((T * T - T) * T)))
    rw [Matrix.mul_assoc, mul_sub, sub_add_cancel] at h1
    rwa [show (T * T - T) * (T * T - T) = (T - 1) * ((T * T - T) * T) by noncomm_ring]
  let E : Matrix ι ι K →+ Matrix ι ι K := AddMonoidHom.mk' (fun M => s • M.map D) fun M N => by
    rw [Matrix.map_add _ (map_add D), smul_add]
  have hE : ∀ M, E M = s • M.map D := fun _ => rfl
  obtain ⟨T', e, e3, v, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
    exists_graded_connection_idempotents (Ideal.Quotient.mk (Ideal.span {s})).mapMatrix E
      (fun X Y => by rw [hE, hE, hE, matrix_map_derivation_mul D hD, smul_add, Matrix.smul_mul, Matrix.mul_smul])
      (fun X => (mapMatrix_mk_eq_zero_iff_matrixDivisibleBy _).2 (matrixDivisibleBy.sm _)) o T (by rw [hE, tha, ← Matrix.mul_assoc, aW])
      (kQ _ (by rw [hE, auxiliaryDerivationDatum, d1Q, Matrix.map_zero _ (map_zero D), smul_zero]))
      ((mapMatrix_mk_eq_zero_iff_matrixDivisibleBy _).2 (by
        rw [show (T * T - T) * a = (T - 1) * (T * a) by noncomm_ring, Ta, mul_sub, ← Matrix.mul_assoc]
        exact (TW.mr _).sub ((matrixDivisibleBy.sm _).ml _)))
      ((mapMatrix_mk_eq_zero_iff_matrixDivisibleBy _).2 (by
        have h1 := (fib' (1 - a - Q) ⟨0, by rw [← dQ, Matrix.mul_assoc, o.cb, Matrix.mul_zero, smul_zero]⟩).ml
          (1 - a - Q)
        rwa [mul_sub, ← Matrix.mul_assoc _ W, Matrix.sub_mul _ Q W, Matrix.sub_mul _ a W, Matrix.one_mul, aW, QW, sub_self,
          sub_zero, Matrix.zero_mul, sub_zero] at h1))
      ((mapMatrix_mk_eq_zero_iff_matrixDivisibleBy _).2 k3) ((mapMatrix_mk_eq_zero_iff_matrixDivisibleBy _).2 k4)
  rw [hE] at r8 r9
  have v' : matrixDivisibleBy s (T' - (3 * T ^ 2 - 2 * T ^ 3)) := (mapMatrix_mk_eq_zero_iff_matrixDivisibleBy _).1 (by rw [map_sub, v, sub_self])
  have sa' : ∀ M : Matrix ι ι K, a * M = M → s • M = W * (Λ2 * M) := fun M hM => by
    rw [← hM, ← Matrix.smul_mul, sa, Matrix.mul_assoc, Matrix.mul_assoc, hM]
  have lem : ∀ (M : Matrix ι ι K) (Z : Matrix κ ι K), a * M = M → matrixDivisibleBy s (M - W * Z) → ∃ A : Matrix κ ι K, M = W * A := by
    rintro M Z hM ⟨Z', h⟩
    refine ⟨Z + Λ2 * Z', matrix_smul_left_cancel hs ?_⟩
    rw [sa' M hM, eq_add_of_sub_eq' h, Matrix.mul_add, ← Matrix.mul_assoc Λ2, hΛ2, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, ← smul_add, Matrix.mul_smul]
  have fx : ∀ M : Matrix ι ι K, (1 - a) * M = 0 → a * M = M := fun M h => by
    rw [sub_mul, one_mul] at h; exact (sub_eq_zero.1 h).symm
  have dT' : d * T' = d * T := by rw [← dQ, Matrix.mul_assoc, r5, Matrix.mul_assoc]
  have se3 : s • e3 = e3 * ys * d := by
    have := kQ (s • (1 : Matrix ι ι K) - ys * d) (by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, dys, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        sub_self])
    have := congrArg (e3 * ·) this
    simp only [← mul_assoc, r12, mul_zero, mul_sub, Matrix.mul_smul, mul_one] at this
    rw [Matrix.mul_assoc]; exact sub_eq_zero.1 this
  obtain ⟨A, hA⟩ := lem _ (-(Λ * ((T * T - T) * (1 - Q)))) (fx _ r3) (by
    have h1 := ((v'.mr (1 - Q)).sub ((fib' (1 - Q) ⟨0, by rw [d1Q, smul_zero]⟩).ml (2 * T - 1))).sub
      ((TW.mr (Λ * ((T * T - T) * (1 - Q)))).ml 2)
    convert h1 using 1
    rw [Matrix.mul_assoc, Matrix.mul_neg]
    generalize W * (Λ * ((T * T - T) * (1 - Q))) = G
    noncomm_ring)
  have c1 : (1 - e - e3) * T' = -(s • e.map D + s • e3.map D) + T' * (1 - e - e3) := by
    rw [sub_mul, sub_mul, r8, r9, mul_sub, mul_sub, one_mul, mul_one]; abel
  obtain ⟨A2, hA2⟩ := lem ((1 - e - e3) * T') (Y * (1 - e - e3)) (by rw [← mul_assoc, r13]) (by
    have h1 := (matrixDivisibleBy.sm (s := s) (-(e.map D + e3.map D) - a.map D * (1 - e - e3)))
    convert h1 using 1
    rw [c1, ← r13, ← mul_assoc T', r1, Ta, r13, sub_mul, Matrix.mul_assoc, Matrix.smul_mul, smul_sub, smul_neg,
      smul_add]
    abel)
  refine ⟨T', e, v', ?_, ?_, ⟨Q, z, A, _, sQ, hA, sa' _ (fx _ r4)⟩, dT', ?_, r7, r8, ?_, e3 * ys, A2,
    Λ2 * (1 - e - e3), d.map D, d, matrix_smul_left_cancel hs ?_, ?_, ?_, ?_, ?_⟩
  · rw [← aW, ← Matrix.mul_assoc, r1, Matrix.mul_assoc]
  · rw [← aW, ← Matrix.mul_assoc, r2, Matrix.zero_mul]
  · rw [← dQ, Matrix.mul_assoc, r6, Matrix.mul_zero]
  · refine (mapMatrix_mk_eq_zero_iff_matrixDivisibleBy _).1 ?_
    rw [map_mul, map_sub, v, ← map_sub, ← map_mul, mapMatrix_mk_eq_zero_iff_matrixDivisibleBy,
      show (1 - (3 * T ^ 2 - 2 * T ^ 3)) * (3 * T ^ 2 - 2 * T ^ 3) =
        (T * T - T) * (T * T - T) * ((3 - 2 * T) * (2 * T + 1)) by noncomm_ring]
    exact k4.mr _
  · have : s • (e3 * ys).map D + T' * (e3 * ys) = e3 * (s • ys.map D + T' * ys) := by
      rw [matrix_map_derivation_mul D hD, Matrix.mul_add, ← Matrix.mul_assoc e3, r9, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, Matrix.mul_assoc]
      abel
    rw [this, ← Matrix.smul_mul, se3, Matrix.mul_assoc, Matrix.mul_add, ← Matrix.mul_assoc d, dT', Matrix.mul_assoc d,
      ← Matrix.mul_add, auxiliaryDerivationDatum, dys, matrix_map_derivation_smul D hD, Ds, one_smul,
      show (1 : Matrix Unit Unit K).map D = 0 from Matrix.ext fun _ _ => by simp [D1], smul_zero, add_zero,
      Matrix.mul_smul, Matrix.mul_one]
  · rw [← dQ, Matrix.mul_assoc, ← Matrix.mul_assoc Q, r11, ← Matrix.mul_assoc, dQ, dys]
  · rw [← Matrix.mul_assoc, r10, Matrix.zero_mul]
  · have : e3 * T' = e3 * ys * d.map D := matrix_smul_left_cancel hs (by
      rw [← Matrix.smul_mul, se3, Matrix.mul_assoc, dT', dT, Matrix.mul_smul])
    rw [← hA2, ← this, ← add_mul, sub_add_cancel]
  · rw [← sa' _ r13, ← se3, ← smul_add, sub_add_cancel]

end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
