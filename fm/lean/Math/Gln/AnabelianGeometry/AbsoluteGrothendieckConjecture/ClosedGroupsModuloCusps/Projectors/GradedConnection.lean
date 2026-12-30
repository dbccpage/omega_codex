import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.OrthogonalIdempotents

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
variable {A : Type} [Ring A] {a b c : A}

theorem conj_idempotentDiagonalPart_eq (o : pjO a b c) {T P g g' : A} (x1 : b * (T * a) = 0) (x2 : c * (T * a) = 0) (x3 : c * (T * b) = 0)
    (k1 : (T * T - T) * a = 0) (k2 : b * ((T * T - T) * b) = 0) (k3 : c * (T * T - T) = 0)
    (k4 : (T * T - T) * (T * T - T) = 0) (pP : P = T - (2 * T - 1) * (T * T - T)) (i1 : g * g' = 1)
    (pg : g = 1 + conjugationNilpotentPart a b c P) : g * (idempotentDiagonalPart a b c T * g') = P := by
  have l := o.l
  have y1 : (2 * T - 1) * (T * T - T) * a = 0 := by rw [mul_assoc, k1, mul_zero]
  have y2 : c * ((2 * T - 1) * (T * T - T)) = 0 := by
    rw [show (2 * T - 1) * (T * T - T) = (T * T - T) * (2 * T - 1) by noncomm_ring, ← mul_assoc, k3, zero_mul]
  have y3 : b * ((2 * T - 1) * (T * T - T) * b) = 0 := by
    rw [mul_assoc, o.dec ((T * T - T) * b), k2, ← mul_assoc c, k3, zero_mul, add_zero, add_zero, ← mul_assoc (2 * T - 1),
      ← mul_assoc b, sub_mul, one_mul, two_mul, add_mul, mul_sub, mul_add, x1, o.ba]
    simp
  have hP : P * P = P := by
    have : P * P - P = -((T * T - T) * (T * T - T)) * ((3 - 2 * T) * (2 * T + 1)) := by rw [pP]; noncomm_ring
    rw [k4, neg_zero, zero_mul] at this
    exact sub_eq_zero.1 this
  generalize (2 * T - 1) * (T * T - T) = N at y1 y2 y3 pP
  have y2' : ∀ X, c * (N * X) = 0 := fun X => by rw [← mul_assoc, y2, zero_mul]
  have hD : idempotentDiagonalPart a b c T = idempotentDiagonalPart a b c P := by
    simp only [idempotentDiagonalPart, pP, sub_mul, mul_sub, y1, y2', y3, mul_zero, sub_zero]
  rw [← mul_assoc, hD, pg, one_add_conjugationNilpotentPart_mul_diagonal o hP, ← pg, mul_assoc, i1, mul_one] <;>
    simp only [pP, sub_mul, mul_sub, y1, y2', x1, x2, x3, mul_zero, sub_zero]

theorem exists_graded_connection_idempotents {B : Type} [Ring B] (φ : A →+* B) (E : A →+ A) (hE : ∀ X Y, E (X * Y) = E X * Y + X * E Y)
    (hφ : ∀ X, φ (E X) = 0) (h : pjO a b c) (T : A) (ha : a * (E a + T * a) = E a + T * a)
    (hc : c * (E (1 - c) + T * (1 - c)) = 0) (k1 : φ ((T * T - T) * a) = 0) (k2 : φ (b * ((T * T - T) * b)) = 0)
    (k3 : φ (c * (T * T - T)) = 0) (k4 : φ ((T * T - T) * (T * T - T)) = 0) :
    ∃ T' e e3 : A, φ T' = φ (3 * T ^ 2 - 2 * T ^ 3) ∧ T' * a = T * a ∧ e * a = 0 ∧
      (1 - a) * ((T' - T) * (1 - c)) = 0 ∧ (1 - a) * ((1 - e) * (1 - c)) = 0 ∧ c * T' = c * T ∧ c * e = 0 ∧
      e * e = e ∧ e * T' = E e + T' * e ∧ e3 * T' = E e3 + T' * e3 ∧ e * e3 = 0 ∧ c * e3 = c ∧ e3 * c = e3 ∧
      a * (1 - e - e3) = 1 - e - e3 := by
  have l := h.l
  have E1 : E 1 = 0 := by have := hE 1 1; simpa using this
  obtain ⟨th, hth⟩ : ∃ th : A → A → A, ∀ U X, th U X = E X + U * X := ⟨_, fun _ _ => rfl⟩
  have tm : ∀ U X Y, th U (X * Y) = th U X * Y + X * E Y := fun U X Y => by
    simp only [hth, hE, add_mul, mul_assoc]; abel
  have ta : ∀ U X Y, th U (X + Y) = th U X + th U Y := fun U X Y => by
    simp only [hth, map_add, mul_add]; abel
  have t0 : ∀ U, th U 0 = 0 := fun U => by simp [hth]
  have t1 : ∀ U, th U 1 = U := fun U => by simp [hth, E1]
  have e1c : 1 - c = a + b := by rw [← h.one]; abel
  have e1a : 1 - a = b + c := by rw [← h.one]; abel
  rw [← hth] at ha hc
  have ha' : ∀ X, a * th T (a * X) = th T (a * X) := fun X => by rw [tm, mul_add, ← mul_assoc, ha, (l _).1.1]
  have hca : ∀ X, c * th T (a * X) = 0 := fun X => by rw [← ha', (l _).2.2.1]
  have hba : ∀ X, b * th T (a * X) = 0 := fun X => by rw [← ha', (l _).2.1.1]
  have hcb : ∀ X, c * th T (b * X) = 0 := fun X => by
    have : b * X = (1 - c) * (b * X) := by rw [sub_mul, one_mul, (l _).2.2.2.1, sub_zero]
    rw [this, tm, mul_add, ← mul_assoc, hc, ← mul_assoc c, mul_sub, mul_one, h.cc]; simp
  set P : A := 3 * T ^ 2 - 2 * T ^ 3 with hP
  obtain ⟨n1, n2, n3⟩ := conjugationNilpotentPart_strictly_triangular h P
  obtain ⟨i1, i2⟩ := one_add_mul_one_sub_add_sq_eq_one h n1 n2 n3
  have hn : φ (conjugationNilpotentPart a b c P) = conjugationNilpotentPart (φ a) (φ b) (φ c) (φ P) := by simp [conjugationNilpotentPart, idempotentDiagonalPart, pjM, map_ofNat]
  generalize conjugationNilpotentPart a b c P = n at n1 n2 n3 i1 i2 hn
  set g := 1 + n with hg
  set g' := 1 - n + n * n with hg'
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = a * th T a + b * th T b + c * th T c := ⟨_, rfl⟩
  have u2 : ∀ X, th T2 X = a * th T (a * X) + b * th T (b * X) + c * th T (c * X) := fun X => by
    rw [tm, tm, tm, hth T2, hT2, h.dec (E X)]
    simp only [mul_add, add_mul, mul_assoc, l, add_zero, zero_add]; abel
  have u3 : ∀ X, th (g * th T2 g') X = g * th T2 (g' * X) := fun X => by
    rw [tm, mul_add, ← mul_assoc g g', i1, one_mul, hth _ X, mul_assoc]; abel
  have ga : g * a = a := by rw [hg, add_mul, n1]; simp
  have ga' : g' * a = a := by rw [hg', add_mul, sub_mul, mul_assoc, n1]; simp
  have cg : c * g = c := by rw [hg, mul_add, n2]; simp
  have cg' : c * g' = c := by rw [hg', mul_add, mul_sub, ← mul_assoc, n2]; simp
  have bn : b * (n * (a + b)) = 0 := by rw [mul_add, n1, zero_add, n3]
  have bnn : b * (n * n) = 0 := by
    have : n * n = n * (a + b) * n := by
      rw [← e1c, mul_assoc, sub_mul, one_mul, n2, sub_zero]
    rw [this, ← mul_assoc, bn, zero_mul]
  have bg' : b * (g' * (a + b)) = b := by
    rw [hg', add_mul, sub_mul, mul_add b, mul_sub b, bn, ← mul_assoc b (n * n), bnn, one_mul, mul_add, h.ba, h.bb]
    simp
  have cg2 : c * (g' * (a + b)) = 0 := by rw [← mul_assoc, cg', mul_add, h.ca, h.cb, add_zero]
  have bg : ∀ X Y, (b + c) * (g * (a * X + b * Y)) = b * Y := fun X Y => by
    have : b * (n * (b * Y)) = 0 := by rw [← mul_assoc n, ← mul_assoc b, n3, zero_mul]
    rw [hg]
    simp only [add_mul, mul_add, one_mul, l, ← mul_assoc n a, ← mul_assoc c n, n1, n2, zero_mul, mul_zero, this,
      add_zero, zero_add]
  have cm : ∀ x, (∀ X, x * th T2 X = th T2 (x * X)) → g * x * g' * (g * th T2 g') =
      E (g * x * g') + g * th T2 g' * (g * x * g') := fun x hx => by
    rw [← hth, u3, mul_assoc _ g', ← mul_assoc g' g, i2, one_mul, mul_assoc, hx, mul_assoc g x, ← mul_assoc g' g, i2,
      one_mul]
  refine ⟨g * th T2 g', g * b * g', g * c * g', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cm b fun X => ?_, cm c fun X => ?_,
    ?_, ?_, ?_, ?_⟩
  · have o := h.map φ
    have pth : ∀ U X, φ (th U X) = φ U * φ X := fun U X => by rw [hth, map_add, hφ, zero_add, map_mul]
    have x1 := congrArg φ (hba 1); have x2 := congrArg φ (hca 1); have x3 := congrArg φ (hcb 1)
    simp only [map_mul, pth, mul_one, map_zero, map_sub] at x1 x2 x3 k1 k2 k3 k4
    have pT2 : φ T2 = idempotentDiagonalPart (φ a) (φ b) (φ c) (φ T) := by simp only [hT2, map_add, map_mul, pth, idempotentDiagonalPart]
    have pP : φ P = φ T - (2 * φ T - 1) * (φ T * φ T - φ T) := by
      simp only [hP, map_sub, map_mul, map_pow, map_ofNat]; noncomm_ring
    have i1' : φ g * φ g' = 1 := by rw [← map_mul, i1, map_one]
    rw [map_mul, pth, pT2]
    have pg : φ g = 1 + conjugationNilpotentPart (φ a) (φ b) (φ c) (φ P) := by rw [hg, map_add, map_one, hn]
    exact conj_idempotentDiagonalPart_eq o x1 x2 x3 k1 k2 k3 k4 pP i1' pg
  · have := u3 a
    rw [ga', u2 a, h.aa, h.ba, h.ca, t0, mul_zero, mul_zero, add_zero, add_zero, ← mul_assoc, ga, ha, hth _ a, hth _ a] at this
    exact add_left_cancel this
  · rw [mul_assoc, ga', mul_assoc, h.ba, mul_zero]
  · have := congrArg ((b + c) * ·) (u3 (a + b))
    rw [u2 (g' * (a + b)), bg', cg2, t0, mul_zero, add_zero, bg] at this
    have e2 : (b + c) * th T (a + b) = b * th T b := by
      have z1 := hba 1; have z2 := hca 1; have z3 := hcb 1
      rw [mul_one] at z1 z2 z3
      simp only [ta, add_mul, mul_add, z1, z2, z3, add_zero, zero_add]
    rw [← e2, hth _ (a + b), hth _ (a + b), mul_add (b + c) (E _), mul_add (b + c) (E _)] at this
    rw [e1a, e1c, sub_mul, mul_sub, add_left_cancel this, sub_self]
  · have := bg 0 1
    rw [mul_zero, zero_add, mul_one] at this
    rw [e1a, e1c, sub_mul, one_mul, mul_assoc, mul_assoc, bg', mul_sub, this]
    simp only [add_mul, mul_add, h.ba, h.bb, h.ca, h.cb]; simp
  · rw [← mul_assoc, cg, u2, cg']
    conv_rhs => rw [← t1 T, h.dec 1, ta, ta]
    simp only [mul_add, l, hca, hcb, zero_add]
    rw [mul_one]
  · rw [← mul_assoc, ← mul_assoc, cg, h.cb, zero_mul]
  · rw [mul_assoc (g * b), ← mul_assoc g', ← mul_assoc g', i2, one_mul, ← mul_assoc, mul_assoc g, h.bb]
  · simp only [u2, mul_add, l, t0, mul_zero, add_zero, zero_add]
  · simp only [u2, mul_add, l, t0, mul_zero, add_zero, zero_add]
  · rw [mul_assoc (g * b), ← mul_assoc g', ← mul_assoc g', i2, one_mul, ← mul_assoc, mul_assoc g, h.bc]; simp
  · rw [← mul_assoc, ← mul_assoc, cg, h.cc, cg']
  · rw [mul_assoc g c, cg', mul_assoc, h.cc]
  · have : 1 - g * b * g' - g * c * g' = a * g' := by
      rw [← ga, ← i1, show a = 1 - b - c by rw [← h.one]; abel]; noncomm_ring
    rw [this, (l _).1.1]

end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
