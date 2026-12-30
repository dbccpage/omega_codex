import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LocalNormalForm.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.Loc

open AbsoluteGrothendieck.SenModuleBundle.Stmt Matrix

theorem matrixLeibnizRule_holds : matrixLeibnizRule := by
  intro K A _ _ _ d m n l M N
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem normalForm_identities_of_central {M : Type*} [Ring M] (X Pi A T dT dA : M) (hX : ∀ y, X * y = y * X)
    (hP : Pi * Pi = Pi) (hT : T = Pi - X * A) (hdT : dT = A * Pi - Pi * A - A - X * dA) :
    (1 - T) * T = X * (Pi * A + A * Pi - A - X * (A * A)) ∧
    (1 - T) * (dT - (Pi * A + A * Pi - A - X * (A * A))) =
      X * ((1 - Pi) * (A * A - dA) - 2 • (A * Pi * A) + X * (A * (A * A - dA))) := by
  subst hT hdT
  have e1 : Pi * X - X * Pi = 0 := by rw [hX, sub_self]
  have e2 : X * A - A * X = 0 := by rw [hX, sub_self]
  have e2' : A * X - X * A = 0 := by rw [hX, sub_self]
  have e3 : Pi * Pi - Pi = 0 := by rw [hP, sub_self]
  constructor
  · have key : (1 - (Pi - X * A)) * (Pi - X * A) = X * (Pi * A + A * Pi - A - X * (A * A))
        - (Pi * Pi - Pi) + (Pi * X - X * Pi) * A + X * (X * A - A * X) * A := by noncomm_ring
    rw [key, e1, e2, e3]; noncomm_ring
  · have key : (1 - (Pi - X * A)) * (A * Pi - Pi * A - A - X * dA - (Pi * A + A * Pi - A - X * (A * A)))
        = X * ((1 - Pi) * (A * A - dA) - 2 • (A * Pi * A) + X * (A * (A * A - dA)))
          + 2 • ((Pi * Pi - Pi) * A) - (Pi * X - X * Pi) * (A * A - dA)
          + X * (A * X - X * A) * (A * A - dA) := by noncomm_ring
    rw [key, e1, e2', e3]; noncomm_ring

theorem normalForm_identities_of_scalar {K M : Type*} [CommRing K] [Ring M] [Algebra K M] (x : K) (Pi A T dT dA : M)
    (hP : Pi * Pi = Pi) (hT : T = Pi - x • A) (hdT : dT = A * Pi - Pi * A - A - x • dA) :
    (1 - T) * T = x • (Pi * A + A * Pi - A - x • (A * A)) ∧
    (1 - T) * (dT - (Pi * A + A * Pi - A - x • (A * A))) =
      x • ((1 - Pi) * (A * A - dA) - 2 • (A * Pi * A) + x • (A * (A * A - dA))) := by
  simp only [Algebra.smul_def x] at hT hdT ⊢
  exact normalForm_identities_of_central _ Pi A T dT dA (fun y => Algebra.commutes x y) hP hT hdT

theorem quotientsOfNormalFormAlgebraic_holds : quotientsOfNormalFormAlgebraic := by
  intro K A _ _ _ d x hx R T g h Q hgh hhg hyp
  set P : Matrix (Fin R) (Fin R) A := Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) with hPdef
  have hPP : P * P = P := by
    rw [hPdef, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hPiPi : g * P * h * (g * P * h) = g * P * h := by
    calc g * P * h * (g * P * h) = g * (P * (h * g) * P) * h := by simp only [mul_assoc]
      _ = g * P * h := by rw [hhg, mul_one, hPP, mul_assoc]
  have dmul : ∀ M N : Matrix (Fin R) (Fin R) A, (M * N).map d = M.map d * N + M * N.map d :=
    fun M N => matrixLeibnizRule_holds K A d R R R M N
  have dsub : ∀ M N : Matrix (Fin R) (Fin R) A, (M - N).map d = M.map d - N.map d :=
    fun M N => by ext; simp
  have dsmul : ∀ M : Matrix (Fin R) (Fin R) A, (x • M).map d = M + x • M.map d := fun M => by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Derivation.leibniz, hx]
    ring
  have dP : P.map d = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ Q <;> simp [hPdef, hi]
    · simp [hPdef, hij]
  have d1 : (1 : Matrix (Fin R) (Fin R) A).map d = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have dh : h.map d = -(h * g.map d * h) := by
    have e : g.map d * h + g * h.map d = 0 := by rw [← dmul, hgh, d1]
    have e' := congrArg (h * ·) e
    simp only [mul_add, mul_zero, ← mul_assoc, hhg, one_mul] at e'
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e'
  have dPi : (g * P * h).map d = g.map d * h * (g * P * h) - g * P * h * (g.map d * h) := by
    rw [dmul, dmul, dP, dh]
    have e : g.map d * h * (g * P * h) = g.map d * P * h := by
      simp only [← mul_assoc]
      rw [mul_assoc (g.map d) h g, hhg, mul_one]
    rw [e]
    noncomm_ring
  have hgm : g.map (fun f => x * d f) = x • g.map d := by ext; simp
  have hT : T = g * P * h - x • (g.map d * h) := by
    have := congrArg (· * h) hyp
    simp only [add_mul, hgm, smul_mul_assoc, mul_assoc T, hgh, mul_one] at this
    exact eq_sub_of_add_eq' this
  have hdT : T.map d = g.map d * h * (g * P * h) - g * P * h * (g.map d * h) - g.map d * h
      - x • (g.map d * h).map d := by
    rw [hT, dsub, dsmul, dPi]
    abel
  exact normalForm_identities_of_scalar x (g * P * h) (g.map d * h) T (T.map d) ((g.map d * h).map d) hPiPi hT hdT

end AbsoluteGrothendieck.SenModuleBundle.Loc
