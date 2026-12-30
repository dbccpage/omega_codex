import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.W
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Classical
variable {F : Type} [Field F]
abbrev affineCurveOfCoefficients (b c : F) : Affine F := ⟨0, b, 0, c, 0⟩
def pointCoordinateRelation {W : Affine F} (Q : W.Point) (X Y : F) : Prop := ∃ h, Q = .some X Y h
theorem exists_pointMap_pointCoordinateRelation {k : Type} [Field k] [Algebra k F] (b c : k) (σ : F →ₐ[k] F) : ∃ A : (affineCurveOfCoefficients (algebraMap k F b) (algebraMap k F c)).Point →+ (affineCurveOfCoefficients (algebraMap k F b) (algebraMap k F c)).Point,
    ∀ Q X Y, pointCoordinateRelation Q X Y → pointCoordinateRelation (A Q) (σ X) (σ Y) := by
  rw [show affineCurveOfCoefficients (algebraMap k F b) (algebraMap k F c) = (affineCurveOfCoefficients b c).baseChange F by ext <;> simp [Affine.baseChange, WeierstrassCurve.baseChange]]
  exact ⟨Point.map σ, by rintro _ X Y ⟨h, rfl⟩; exact ⟨_, rfl⟩⟩
variable {b c X Y X' Y' : F} {P Q R : (affineCurveOfCoefficients b c).Point}
theorem eq_zero_or_exists_pointCoordinateRelation (Q : (affineCurveOfCoefficients b c).Point) : Q = 0 ∨ ∃ X Y, pointCoordinateRelation Q X Y := by
  rcases Q with _ | ⟨X, Y, h⟩
  exacts [.inl rfl, .inr ⟨X, Y, h, rfl⟩]
theorem affineCurveOfCoefficients_nonsingular_iff : (affineCurveOfCoefficients b c).Nonsingular X Y ↔ Y ^ 2 = X ^ 3 + b * X ^ 2 + c * X ∧ (3 * X ^ 2 + 2 * b * X + c ≠ 0 ∨ 2 * Y ≠ 0) := by
  rw [nonsingular_iff', equation_iff]
  simp only [zero_mul, add_zero, zero_sub, neg_ne_zero]
theorem exists_point_pointCoordinateRelation (d : c ^ 2 * (b ^ 2 - 4 * c) ≠ 0) (h : Y ^ 2 = X ^ 3 + b * X ^ 2 + c * X) [CharZero F] : ∃ Q : (affineCurveOfCoefficients b c).Point, pointCoordinateRelation Q X Y := ⟨_, affineCurveOfCoefficients_nonsingular_iff.2 ⟨h, by
  by_contra! o
  have y : Y = 0 := by simpa using o.2
  rw [y] at h
  obtain rfl | x := eq_or_ne X 0
  · exact d (by linear_combination c * (b ^ 2 - 4 * c) * o.1)
  have q : X ^ 2 + b * X + c = 0 := mul_left_cancel₀ x (by linear_combination -h)
  have r : 2 * X + b = 0 := mul_left_cancel₀ x (by linear_combination o.1 - q)
  exact d (by linear_combination c ^ 2 * ((2 * X + b) * r - 4 * q))⟩, rfl⟩
theorem pointCoordinateRelation.eq (h : pointCoordinateRelation Q X Y) : Y ^ 2 = X ^ 3 + b * X ^ 2 + c * X := (affineCurveOfCoefficients_nonsingular_iff.1 h.1).1
theorem pointCoordinateRelation.ne (h : pointCoordinateRelation Q X Y) : Q ≠ 0 := h.2 ▸ Point.some_ne_zero _
theorem pointCoordinateRelation.inj (h : pointCoordinateRelation Q X Y) (h' : pointCoordinateRelation Q X' Y') : X = X' ∧ Y = Y' := by simpa using h.2.symm.trans h'.2
theorem pointCoordinateRelation.ext (h : pointCoordinateRelation Q X Y) (h' : pointCoordinateRelation R X Y) : Q = R := h.2.trans h'.2.symm
theorem pointCoordinateRelation.neg (h : pointCoordinateRelation Q X Y) : pointCoordinateRelation (-Q) X (-Y) := by
  obtain ⟨h, rfl⟩ := h
  have : pointCoordinateRelation (-Point.some X Y h) X ((affineCurveOfCoefficients b c).negY X Y) := ⟨_, rfl⟩
  simpa [negY] using this
theorem pointCoordinateRelation.or (h : pointCoordinateRelation Q X Y) (h' : pointCoordinateRelation R X Y') : Q = R ∨ Q = -R := by
  rw [h.2, h'.2]; exact Point.X_eq_iff.1 rfl
theorem pointCoordinateRelation.add (h : pointCoordinateRelation Q X Y) (h' : pointCoordinateRelation R X' Y') (n : Q + R ≠ 0) : ∃ l Z, Z = l ^ 2 - b - X - X' ∧ pointCoordinateRelation (Q + R) Z (-(l * (Z - X) + Y)) ∧ l * (X - X') = Y - Y' ∧
    l * (Y + Y') = X ^ 2 + X * X' + X' ^ 2 + b * (X + X') + c ∧ (X - X' ≠ 0 ∨ Y + Y' ≠ 0) := by
  have e := h.eq
  have e' := h'.eq
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  have o : ¬(X = X' ∧ Y = (affineCurveOfCoefficients b c).negY X' Y') := fun o => n (Point.add_of_Y_eq o.1 o.2)
  have : pointCoordinateRelation _ _ _ := ⟨_, Point.add_some o (h₁ := h) (h₂ := h')⟩
  refine ⟨(affineCurveOfCoefficients b c).slope X X' Y Y', _, rfl, by simpa [addY, negAddY, addX, negY] using this, ?_⟩
  by_cases x : X = X'
  · have y := fun y => o ⟨x, y⟩
    obtain rfl := Y_eq_of_Y_ne h.1 h'.1 x y
    subst x
    have z : Y + Y ≠ 0 := fun z => y (by simpa [negY] using eq_neg_of_add_eq_zero_left z)
    rw [slope_of_Y_ne rfl y]
    refine ⟨by simp, ?_, .inr z⟩
    rw [show Y - (affineCurveOfCoefficients b c).negY X Y = Y + Y by simp [negY], div_mul_cancel₀ _ z]
    ring
  have z := sub_ne_zero.2 x
  rw [slope_of_X_ne x]
  refine ⟨div_mul_cancel₀ _ z, ?_, .inl z⟩
  rw [div_mul_eq_mul_div, div_eq_iff z]
  linear_combination e - e'
theorem coordinates_nsmul_mem_subfield (K : Subfield F) (hb : b ∈ K) (hc : c ∈ K) (h : ∀ X Y, pointCoordinateRelation Q X Y → X ∈ K ∧ Y ∈ K) (n : ℕ) : ∀ X Y, pointCoordinateRelation (n • Q) X Y → X ∈ K ∧ Y ∈ K := by
  induction n with
  | zero => exact fun X Y o => (o.ne (zero_nsmul _)).elim
  | succ n i =>
    intro X Y o
    rw [succ_nsmul] at o
    obtain z | ⟨A, B, a⟩ := eq_zero_or_exists_pointCoordinateRelation (n • Q)
    · exact h X Y (by rwa [z, zero_add] at o)
    obtain z | ⟨A', B', a'⟩ := eq_zero_or_exists_pointCoordinateRelation Q
    · exact (a.ne (by rw [z, nsmul_zero])).elim
    obtain ⟨l, Z, z, s, r1, r2, r3⟩ := a.add a' o.ne
    obtain ⟨rfl, rfl⟩ := o.inj s
    obtain ⟨m1, m2⟩ := i _ _ a
    obtain ⟨m3, m4⟩ := h _ _ a'
    have m5 : l ∈ K := r3.elim (fun r => by rw [eq_div_of_mul_eq r r1]; exact div_mem (sub_mem m2 m4) (sub_mem m1 m3)) fun r => by
      rw [eq_div_of_mul_eq r r2]
      exact div_mem (add_mem (add_mem (add_mem (add_mem (pow_mem m1 2) (mul_mem m1 m3)) (pow_mem m3 2)) (mul_mem hb (add_mem m1 m3))) hc) (add_mem m2 m4)
    have : X ∈ K := by rw [z]; exact sub_mem (sub_mem (sub_mem (pow_mem m5 2) hb) m1) m3
    exact ⟨this, neg_mem (add_mem (mul_mem m5 (sub_mem this m1)) m2)⟩
variable [CharZero F]
theorem derivation_coordinates_nsmul {k : Type} [Field k] [Algebra k F] (D : Derivation k F F) (hb : D b = 0) (hc : D c = 0) (h : pointCoordinateRelation P X Y) (d : D X = 2 * Y) (y : Y ≠ 0) (n : ℕ) :
    ∃ A B, pointCoordinateRelation ((n + 1) • P) A B ∧ D A = 2 * (n + 1) * B ∧ D B = (n + 1) * (3 * A ^ 2 + 2 * b * A + c) := by
  have d' : D Y = 3 * X ^ 2 + 2 * b * X + c := mul_left_cancel₀ (mul_ne_zero two_ne_zero y) (by
    have := congrArg D h.eq
    simp only [pow_succ, pow_zero, one_mul, map_add, Derivation.leibniz, smul_eq_mul, hb, hc, d] at this
    linear_combination this)
  induction n with
  | zero => exact ⟨X, Y, by simpa using h, by simpa using d, by simpa using d'⟩
  | succ n i =>
    obtain ⟨A, B, a, a1, a2⟩ := i
    obtain ⟨l, Z, z, s, r1, r2, r3⟩ := a.add h fun o => by
      obtain ⟨rfl, rfl⟩ := (eq_neg_of_add_eq_zero_left o ▸ a).inj h.neg
      exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega : 2 * (n + 2) ≠ 0)) y (by push_cast; linear_combination a1 - d)
    have e1 := congrArg D r1
    have e2 := congrArg D r2
    have e3 := congrArg D z
    simp only [pow_succ, pow_zero, one_mul, map_add, map_sub, Derivation.leibniz, smul_eq_mul, hb, hc, d, d', a1, a2] at e1 e2 e3
    obtain rfl : B = Y + l * (A - X) := by linear_combination -r1
    have hc' : c = l * (2 * Y + l * (A - X)) - (A ^ 2 + A * X + X ^ 2 + b * (A + X)) := by linear_combination -r2
    have dl : D l = (n + 1) * (A - Z) + (X - Z) := r3.elim (fun r => mul_left_cancel₀ r (by rw [z]; linear_combination e1 + n * hc')) fun r => mul_left_cancel₀ r (by rw [z]; linear_combination e2 - l * (n + 2) * hc')
    refine ⟨Z, _, succ_nsmul P (n + 1) ▸ s, by rw [e3, dl]; push_cast; ring, ?_⟩
    rw [map_neg, map_add, a2]
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, e3, dl, a1]
    push_cast
    rw [z]
    linear_combination -(2 * n + 3) * hc'
theorem exists_polynomial_vanishing_on_torsion (h : pointCoordinateRelation P X Y) (t : ∀ n ≠ 0, n • P ≠ 0) (n : ℕ) : n ≠ 0 → ∃ φ ψ : F[X], φ.natDegree ≤ n ^ 2 ∧ ψ.natDegree + 1 ≤ n ^ 2 ∧ ψ.eval X ≠ 0 ∧
    ∀ (Q : (affineCurveOfCoefficients b c).Point) u w, pointCoordinateRelation Q u w → (n • Q = 0 → ψ.eval u = 0) ∧ ∀ A B, pointCoordinateRelation (n • Q) A B → φ.eval u = A * ψ.eval u := by
  induction n using Nat.strong_induction_on with | _ n i =>
  intro n0
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨φ, ψ, d1, d2, d3, d4⟩ := i m (by omega) (by omega)
    refine ⟨(φ ^ 2 - C c * ψ ^ 2) ^ 2, 4 * ψ * φ * (φ ^ 2 + C b * φ * ψ + C c * ψ ^ 2), ?_, Nat.add_le_of_le_sub (Nat.pos_of_ne_zero (by positivity)) ?_, ?_, fun Q u w q => ?_⟩
    · rw [mul_pow]; compute_degree; omega
    · rw [mul_pow]; compute_degree; omega
    · obtain ⟨A, B, a⟩ := (eq_zero_or_exists_pointCoordinateRelation _).resolve_left (t m (by omega))
      obtain ⟨-, -, -, -, -, -, r⟩ := a.add a (by rw [← add_nsmul]; exact t _ (by omega))
      simp only [eval_mul, eval_add, eval_pow, eval_C, eval_ofNat, (d4 _ _ _ h).2 _ _ a]
      convert mul_ne_zero (pow_ne_zero 2 (r.resolve_left (by simp))) (pow_ne_zero 4 d3) using 1
      linear_combination -4 * ψ.eval X ^ 4 * a.eq
    rw [two_mul, add_nsmul]
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_ofNat]
    obtain z | ⟨A, B, a⟩ := eq_zero_or_exists_pointCoordinateRelation (m • Q)
    · exact ⟨fun _ => by simp [(d4 _ _ _ q).1 z], fun A B a => (a.ne (by simp [z])).elim⟩
    rw [(d4 _ _ _ q).2 _ _ a]
    refine ⟨fun o => ?_, fun Z _ o => ?_⟩
    · have := (a.inj (neg_eq_of_add_eq_zero_left o ▸ a.neg :)).2
      linear_combination -4 * ψ.eval u ^ 4 * a.eq + 2 * ψ.eval u ^ 4 * B * this
    obtain ⟨l, _, rfl, s, -, r, -⟩ := a.add a o.ne
    rw [(o.inj s).1]
    linear_combination ψ.eval u ^ 4 * (4 * l ^ 2 * a.eq - (2 * l * B + 3 * A ^ 2 + 2 * b * A + c) * r)
  obtain rfl | m0 := eq_or_ne m 0
  · exact ⟨.X, 1, by simp, by simp, by simp, fun Q u w q => ⟨fun o => (q.ne (by simpa using o)).elim, fun A B a => by simpa using (q.inj (by simpa using a)).1⟩⟩
  obtain ⟨φ, ψ, d1, d2, d3, d4⟩ := i m (by omega) m0
  obtain ⟨φ', ψ', e1, e2, e3, e4⟩ := i (m + 1) (by omega) (by omega)
  rw [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring] at e1 e2
  rw [show (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 by ring]
  refine ⟨2 * (φ * φ' + C c * ψ * ψ') * (φ * ψ' + φ' * ψ) + 4 * C b * φ * φ' * ψ * ψ' - .X * (φ * ψ' - φ' * ψ) ^ 2, (φ * ψ' - φ' * ψ) ^ 2, ?_, Nat.succ_le_succ ?_, ?_, fun Q u w q => ?_⟩
  · compute_degree; omega
  · compute_degree; omega
  · obtain ⟨A, B, a⟩ := (eq_zero_or_exists_pointCoordinateRelation _).resolve_left (t m m0)
    obtain ⟨A', B', a'⟩ := (eq_zero_or_exists_pointCoordinateRelation _).resolve_left (t (m + 1) (by omega))
    simp only [eval_mul, eval_sub, eval_pow, (d4 _ _ _ h).2 _ _ a, (e4 _ _ _ h).2 _ _ a']
    have : A - A' ≠ 0 := fun o => ((sub_eq_zero.1 o ▸ a :).or a').elim (fun o => h.ne (by simpa [succ_nsmul] using o)) fun o => t (m + (m + 1)) (by omega) (by rw [add_nsmul, o, neg_add_cancel])
    convert pow_ne_zero 2 (mul_ne_zero this (mul_ne_zero d3 e3)) using 2
    ring
  rw [show 2 * m + 1 = m + 1 + m by ring, add_nsmul]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat]
  obtain z | ⟨A, B, a⟩ := eq_zero_or_exists_pointCoordinateRelation (m • Q)
  · have z' : (m + 1) • Q = Q := by rw [succ_nsmul, z, zero_add]
    rw [(d4 _ _ _ q).1 z, (e4 _ _ _ q).2 _ _ (z'.symm ▸ q :), z, z', add_zero]
    exact ⟨fun o => (q.ne o).elim, fun A B a => by rw [(a.inj q).1]; ring⟩
  obtain z | ⟨A', B', a'⟩ := eq_zero_or_exists_pointCoordinateRelation ((m + 1) • Q)
  · obtain rfl : A = u := ((eq_neg_of_add_eq_zero_left (succ_nsmul Q m ▸ z) ▸ a :).inj q.neg).1
    rw [(e4 _ _ _ q).1 z, (d4 _ _ _ q).2 _ _ a, z, zero_add]
    exact ⟨fun o => (a.ne o).elim, fun _ _ o => by rw [(o.inj a).1]; ring⟩
  rw [(d4 _ _ _ q).2 _ _ a, (e4 _ _ _ q).2 _ _ a']
  refine ⟨fun o => by rw [((eq_neg_of_add_eq_zero_left o ▸ a' :).inj a.neg).1]; ring, fun Z _ o => ?_⟩
  have e : (m + 1) • Q + -(m • Q) = Q := by rw [succ_nsmul]; abel
  obtain ⟨l, _, rfl, s, r, -⟩ := a'.add a o.ne
  obtain ⟨l', _, z, s', r', -⟩ := a'.add a.neg (e.symm ▸ q.ne :)
  rw [e] at s'
  rw [(o.inj s).1]
  replace z := (q.inj s').1.trans z
  linear_combination -(ψ.eval u * ψ'.eval u) ^ 2 * ((A - A') ^ 2 * z + (l * (A' - A) + (B' - B)) * r + (l' * (A' - A) + (B' + B)) * r' + 2 * a.eq + 2 * a'.eq)
theorem torsion_mem_of_subgroup_card_prime_sq {p : ℕ} [hp : Fact p.Prime] (h : pointCoordinateRelation P X Y) (t : ∀ n ≠ 0, n • P ≠ 0) (G : AddSubgroup (affineCurveOfCoefficients b c).Point) (g : ∀ Q ∈ G, p • Q = 0) (f : Fin p × Fin p → G) (i : f.Injective) (q : p • Q = 0) : Q ∈ G := by
  obtain ⟨φ, ψ, -, d, z, k⟩ := exists_polynomial_vanishing_on_torsion h t p hp.1.ne_zero
  let H := (nsmulAddMonoidHom (α := (affineCurveOfCoefficients b c).Point) p).ker
  let s (u : F) : (affineCurveOfCoefficients b c).Point := if o : ∃ Q : (affineCurveOfCoefficients b c).Point, ∃ w, pointCoordinateRelation Q u w then o.choose else 0
  let T : Finset (affineCurveOfCoefficients b c).Point := insert 0 (ψ.roots.toFinset.image s ∪ ψ.roots.toFinset.image fun u => -s u)
  have le : (H : Set (affineCurveOfCoefficients b c).Point) ⊆ (T : Set (affineCurveOfCoefficients b c).Point) := fun Q m => by
    obtain rfl | ⟨u, w, a⟩ := eq_zero_or_exists_pointCoordinateRelation Q
    · exact Finset.mem_insert_self _ _
    have r : u ∈ ψ.roots.toFinset := by simpa using ⟨fun o => z (by simp [o]), (k _ _ _ a).1 m⟩
    have o : ∃ Q : (affineCurveOfCoefficients b c).Point, ∃ w, pointCoordinateRelation Q u w := ⟨Q, w, a⟩
    refine Finset.mem_insert_of_mem (Finset.mem_union.2 ((a.or o.choose_spec.choose_spec).imp (fun e => ?_) fun e => ?_)) <;> exact Finset.mem_image.2 ⟨u, r, by simp only [s, dif_pos o, ← e]⟩
  have : Finite H := T.finite_toSet.subset le
  have c1 : Nat.card H ≤ T.card := (Nat.card_mono T.finite_toSet le).trans_eq (by simp)
  have c2 := (Multiset.toFinset_card_le _).trans ψ.card_roots'
  have c3 : T.card ≤ ψ.natDegree + ψ.natDegree + 1 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans c2) (Finset.card_image_le.trans c2))))
  obtain ⟨n, e⟩ := IsPGroup.iff_card.1 (show IsPGroup p (Multiplicative H) from fun x => ⟨1, by rw [pow_one]; exact Subtype.ext x.2⟩)
  replace e : Nat.card H = p ^ n := e
  have : Finite G := .of_injective _ (AddSubgroup.inclusion_injective (show G ≤ H from g))
  have l : p ^ n < p ^ 3 := by have := hp.1.two_le; nlinarith
  refine (AddSubgroup.eq_of_le_of_card_ge (show G ≤ H from g) (e.trans_le ((pow_le_pow_right₀ hp.1.one_le (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.1.one_lt).1 l))).trans ?_))).ge q
  simpa [sq] using Nat.card_le_card_of_injective f i
end ProPGrothendieck.CurveTowers.U.W
