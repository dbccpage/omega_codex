import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.Point WeierstrassCurve.Affine.CoordinateRing
variable {F K : Type} [Field F] [Field K] (ι : F →+* K) {W : WeierstrassCurve.Affine F} {u w : F}
variable (u w) in
def isPolynomialInSlope (n : ℕ) (r : W.CoordinateRing) : Prop := ∃ H : (MvPolynomial (Fin 2) F)[X], H.natDegree ≤ n ∧ ∀ (x y : K) (φ : W.CoordinateRing →+* K), (∀ P, φ (mk W (C P)) = P.eval₂ ι x) → φ (mk W X) = y → x ≠ ι u →
  φ r = (x - ι u) ^ n * H.eval₂ (MvPolynomial.eval₂Hom ι ![x, y]) ((y + ι w) / (x - ι u))
theorem isPolynomialInSlope_zero (r : W.CoordinateRing) : isPolynomialInSlope ι u w 0 r := by
  obtain ⟨A, B, rfl⟩ := exists_smul_basis_eq r
  refine ⟨C (A.eval₂ MvPolynomial.C (.X 0) + B.eval₂ MvPolynomial.C (.X 0) * .X 1), by simp only [natDegree_C, le_rfl], fun x y φ a b _ => ?_⟩
  have : (MvPolynomial.eval₂Hom ι ![x, y]).comp MvPolynomial.C = ι := RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..
  rw [eval₂_C, smul, smul]
  simp only [map_add, map_mul, hom_eval₂, this, a, b, map_one, MvPolynomial.eval₂Hom_X']
  simp
variable {ι}
theorem isPolynomialInSlope_add {n} {r s : W.CoordinateRing} : isPolynomialInSlope ι u w n r → isPolynomialInSlope ι u w n s → isPolynomialInSlope ι u w n (r + s) := fun ⟨H, a, b⟩ ⟨G, c, d⟩ =>
  ⟨H + G, natDegree_add_le_of_degree_le a c, fun x y φ e f g => by rw [map_add, b x y φ e f g, d x y φ e f g, eval₂_add, mul_add]⟩
theorem isPolynomialInSlope_mul {m n} {r s : W.CoordinateRing} : isPolynomialInSlope ι u w m r → isPolynomialInSlope ι u w n s → isPolynomialInSlope ι u w (m + n) (r * s) := fun ⟨H, a, b⟩ ⟨G, c, d⟩ =>
  ⟨H * G, natDegree_mul_le_of_le a c, fun x y φ e f g => by rw [map_mul, b x y φ e f g, d x y φ e f g, eval₂_mul, pow_add, mul_mul_mul_comm]⟩
theorem isPolynomialInSlope_of_mem_XYIdeal_pow (n : ℕ) : ∀ r ∈ XYIdeal W u (C (-w)) ^ n, isPolynomialInSlope ι u w n r := by
  induction n with
  | zero => exact fun r _ => isPolynomialInSlope_zero ι r
  | succ n i =>
    intro r m
    rw [pow_succ] at m
    refine Submodule.mul_induction_on m (fun a k b o => isPolynomialInSlope_mul (i a k) ?_) fun _ _ => isPolynomialInSlope_add
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 o
    refine isPolynomialInSlope_add (isPolynomialInSlope_mul (n := 1) (isPolynomialInSlope_zero ι c) ⟨1, by simp, fun x y φ e f g => ?_⟩) (isPolynomialInSlope_mul (n := 1) (isPolynomialInSlope_zero ι d) ⟨X, by simp, fun x y φ e f g => ?_⟩)
    · rw [XClass, e]; simp
    · rw [YClass, map_sub, map_sub, e, f, eval₂_X, pow_one, mul_div_cancel₀ _ (sub_ne_zero.2 g)]; simp
theorem mem_pow_and_associated_mul_conj {R : Type} [CommRing R] [IsDomain R] {I J : Ideal R} {n : ℕ} {r a b : R} {σ : R →+* R} (e : I ^ n * J = .span {r}) (x : I * I.map σ = .span {a}) (y : J * J.map σ = .span {b}) :
    r ∈ I ^ n ∧ Associated (a ^ n * b) (r * σ r) := ⟨(Ideal.mul_le_inf (e.ge (Ideal.mem_span_singleton_self r))).1, Ideal.span_singleton_eq_span_singleton.1 (by
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← x, ← y, mul_pow, mul_mul_mul_comm, ← Ideal.map_pow, ← Ideal.map_mul, e,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton])⟩
theorem dvd_of_mk_C_dvd_mk_C {P Q : F[X]} : mk W (C P) ∣ mk W (C Q) → P ∣ Q := fun ⟨r, e⟩ => by
  obtain ⟨A, B, rfl⟩ := exists_smul_basis_eq r
  exact ⟨A, (sub_eq_zero.1 (smul_basis_eq_zero (W' := W) (p := P * A - Q) (q := P * B) (by rw [smul, smul] at e ⊢; simp only [map_mul, map_sub]; linear_combination -e)).1).symm⟩
theorem exists_coordinateRing_hom_of_sq_eq {f : F[X]} (wp : W.polynomial = X ^ 2 - C f) {S : Type} [CommRing S] (i : F[X] →+* S) (y : S) (e : y ^ 2 = i f) : ∃ φ : W.CoordinateRing →+* S, (∀ P, φ (mk W (C P)) = i P) ∧ φ (mk W X) = y :=
  ⟨AdjoinRoot.lift i y (by rw [wp, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, e, sub_self]), fun P => by rw [AdjoinRoot.lift_mk, eval₂_C], by rw [AdjoinRoot.lift_mk, eval₂_X]⟩
theorem XYIdeal_mul_map_conj_eq_span {f : F[X]} (wp : W.polynomial = X ^ 2 - C f) (ny : ∀ x y, W.negY x y = -y) : ∃ σ : W.CoordinateRing →+* W.CoordinateRing,
    (∀ A B : F[X], (A • 1 + B • mk W X) * σ (A • 1 + B • mk W X) = mk W (C (A ^ 2 - B ^ 2 * f))) ∧ ∀ {x y}, W.Nonsingular x y → XYIdeal W x (C y) * (XYIdeal W x (C y)).map σ = .span {mk W (C (X - C x))} := by
  have y2 : mk W X ^ 2 = mk W (C f) := by rw [← sub_eq_zero, ← map_pow, ← map_sub, ← wp]; exact AdjoinRoot.mk_self
  obtain ⟨σ, s1, s2⟩ := exists_coordinateRing_hom_of_sq_eq wp ((mk W).comp C) (-mk W X) (by rw [neg_sq]; exact y2)
  refine ⟨σ, fun A B => ?_, fun {x y} a => ?_⟩
  · rw [smul, smul]
    simp only [map_mul, map_sub, map_add, map_pow, map_one, s1, s2, RingHom.comp_apply, ← y2]
    ring
  rw [mul_comm]
  refine Eq.trans (congrArg (· * _) ?_) (XYIdeal_neg_mul a)
  have : σ (YClass W (C y)) = -YClass W (C (-y)) := by simp only [YClass, map_sub, map_neg, s1, s2, RingHom.comp_apply]; ring
  rw [ny, XYIdeal, XYIdeal, Ideal.map_span, Set.image_pair, this, Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_neg, XClass, s1]
  rfl
variable [DecidableEq F]
theorem exists_XYIdeal_pow_mul_eq_span {P : W.Point} (h : W.Nonsingular u w) {n : ℕ} (z : n • some u w h + P = 0) : ∃ J r, XYIdeal W u (C w) ^ n * J = .span {r} ∧ (J = ⊤ ∨ ∃ x y a, P = some x y a ∧ J = XYIdeal W x (C y)) := by
  obtain ⟨J, U, a, b, d⟩ : ∃ (J : Ideal W.CoordinateRing) (U : (FractionalIdeal (nonZeroDivisors W.CoordinateRing) W.FunctionField)ˣ), U.1 = J ∧
      toClass P = .ofMul (ClassGroup.mk W.FunctionField U) ∧ (J = ⊤ ∨ ∃ x y a, P = some x y a ∧ J = XYIdeal W x (C y)) := by
    rcases P with _ | ⟨x, y, a⟩
    · exact ⟨⊤, 1, by simp, by rw [map_one]; exact toClass_zero, .inl rfl⟩
    · exact ⟨_, _, XYIdeal'_eq a, toClass_some a, .inr ⟨_, _, _, rfl, rfl⟩⟩
  have z := congrArg toClass z
  rw [map_add, map_nsmul, b, show toClass (some u w h) = .ofMul (ClassGroup.mk W.FunctionField (XYIdeal' h)) from toClass_some h, toClass_zero, ← ofMul_pow, ← ofMul_mul, ofMul_eq_zero, ← map_pow, ← map_mul] at z
  obtain ⟨r, -, e⟩ := (ClassGroup.mk_eq_one_of_coe_ideal (I' := XYIdeal W u (C w) ^ n * J) (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, XYIdeal'_eq, a, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow])).1 z
  exact ⟨J, r, e, d⟩
variable (ι)
theorem exists_eval_add_eval_mul_eq_pow_mul_slope_poly (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (h : W.Nonsingular u w) (n : ℕ) : ∃ A B q : F[X], ∃ κ ≠ 0, (q = 1 ∨ ∃ x y a, n • some u w h = some x y a ∧ q = X - C x) ∧
    A ^ 2 - B ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) = C κ * ((X - C u) ^ n * q) ∧ ∃ H : (MvPolynomial (Fin 2) F)[X], H.natDegree ≤ n ∧ ∀ x y : K,
      y ^ 2 = x ^ 3 + ι W.a₂ * x ^ 2 + ι W.a₄ * x + ι W.a₆ → x ≠ ι u → A.eval₂ ι x + B.eval₂ ι x * y = (x - ι u) ^ n * H.eval₂ (MvPolynomial.eval₂Hom ι ![x, y]) ((y + ι w) / (x - ι u)) := by
  obtain ⟨f, hf⟩ : ∃ f, f = X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ := ⟨_, rfl⟩
  have wp : W.polynomial = X ^ 2 - C f := by simp [polynomial, h1, h3, hf]
  have ny : ∀ x y, W.negY x y = -y := fun x y => by simp [negY, h1, h3]
  obtain ⟨σ, nm, xy⟩ := XYIdeal_mul_map_conj_eq_span wp ny
  have h' : W.Nonsingular u (-w) := by rw [← ny u w]; exact (nonsingular_neg ..).2 h
  obtain ⟨J, r, e, j⟩ := exists_XYIdeal_pow_mul_eq_span (P := n • some u w h) h' (n := n) (by rw [← nsmul_add, add_of_Y_eq rfl (ny u w).symm, nsmul_zero])
  obtain ⟨q, c, d⟩ : ∃ q, J * J.map σ = .span {mk W (C q)} ∧ (q = 1 ∨ ∃ x y a, n • some u w h = some x y a ∧ q = X - C x) := by
    obtain rfl | ⟨x, y, a, o, rfl⟩ := j
    · exact ⟨1, by rw [C_1, map_one, Ideal.span_singleton_one, Ideal.map_top, Ideal.mul_top], .inl rfl⟩
    · exact ⟨_, xy a, .inr ⟨_, _, _, o, rfl⟩⟩
  obtain ⟨H, g, k⟩ := isPolynomialInSlope_of_mem_XYIdeal_pow (ι := ι) n r (mem_pow_and_associated_mul_conj e (xy h') c).1
  have as : Associated (mk W (C ((X - C u) ^ n * q))) (r * σ r) := by
    rw [C_mul, map_mul, C_pow, map_pow]; exact (mem_pow_and_associated_mul_conj e (xy h') c).2
  obtain ⟨A, B, rfl⟩ := exists_smul_basis_eq r
  rw [nm] at as
  obtain ⟨v, o⟩ := associated_of_dvd_dvd (dvd_of_mk_C_dvd_mk_C as.dvd) (dvd_of_mk_C_dvd_mk_C as.symm.dvd)
  obtain ⟨κ, k0, k1⟩ := Polynomial.isUnit_iff.1 v.isUnit
  refine ⟨A, B, q, κ, k0.ne_zero, d, by rw [← hf, ← o, k1, mul_comm], H, g, fun x y e t => ?_⟩
  obtain ⟨φ, a, b⟩ := exists_coordinateRing_hom_of_sq_eq wp (eval₂RingHom ι x) y (by simpa [hf] using e)
  rw [← k x y φ a b t, smul, smul, map_add, map_mul, map_mul, a, a, b, map_one, mul_one, coe_eval₂RingHom]
end ProPGrothendieck.CurveTowers.U
