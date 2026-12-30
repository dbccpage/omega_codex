import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.PolynomialMatrixLine
open PadicHodge
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def matrixLinePolynomial {R : Type} [CommRing R] (G G' : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (Polynomial R) :=
  (1 - (Polynomial.X : Polynomial R)) • G.map Polynomial.C + (Polynomial.X : Polynomial R) • G'.map Polynomial.C

theorem eval2_det_matrixLinePolynomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : S)
    (G G' : Matrix (Fin n) (Fin n) R) :
    (matrixLinePolynomial G G').det.eval₂ f s = ((1 - s) • G.map f + s • G'.map f).det := by
  rw [← Polynomial.coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [matrixLinePolynomial, RingHom.mapMatrix_apply]
  ring

theorem eval_zero_det_matrixLinePolynomial {R : Type} [CommRing R] (G G' : Matrix (Fin n) (Fin n) R) :
    (matrixLinePolynomial G G').det.eval 0 = G.det := by
  show Polynomial.eval₂ (RingHom.id R) 0 _ = _
  rw [eval2_det_matrixLinePolynomial]
  simp

theorem eval_one_det_matrixLinePolynomial {R : Type} [CommRing R] (G G' : Matrix (Fin n) (Fin n) R) :
    (matrixLinePolynomial G G').det.eval 1 = G'.det := by
  show Polynomial.eval₂ (RingHom.id R) 1 _ = _
  rw [eval2_det_matrixLinePolynomial]
  simp

theorem eq_zero_of_t_pow_mul_eq_zero₄ {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) (k : ℕ) :
    ∀ y : BmaxPlusWithCoefficients p A, tB p A ^ k * y = 0 → y = 0 := by
  induction k with
  | zero => intro y hy; simpa using hy
  | succ k ih =>
    intro y hy
    apply eq_zero_of_t_mul_eq_zero₂ hA
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact hy

theorem a0_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (hA : Coef p A) (δ δ' : Dat lam o)
    (hP : δ'.P = δ.P) : δ'.A0 = δ.A0 := by
  have e : δ.P * (δ'.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) = δ.P * δ.A0 := by
    rw [← hP, ← δ'.phi, hP]
    exact δ.phi
  have hdet : ∀ y : BmaxPlusWithCoefficients p A, δ.P.det * y = 0 → y = 0 := by
    intro y hy
    have hd : δ.P.det * δ.Q.det = (tB p A ^ δ.c) ^ Fintype.card (Fin n) := by
      rw [← Matrix.det_mul, δ.PQ, Matrix.det_smul, Matrix.det_one, mul_one]
    apply eq_zero_of_t_pow_mul_eq_zero₄ hA (δ.c * Fintype.card (Fin n))
    rw [pow_mul, ← hd, mul_comm (δ.P.det), mul_assoc, hy, mul_zero]
  have hX : δ.P.det • ((δ'.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) - δ.A0) = 0 := by
    calc δ.P.det • ((δ'.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) - δ.A0)
        = (δ.P.adjugate * δ.P) * ((δ'.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) - δ.A0) := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, Matrix.mul_sub, e, sub_self, Matrix.mul_zero]
  apply Units.ext
  ext i j
  have h1 := congrFun (congrFun hX i) j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.zero_apply] at h1
  exact sub_eq_zero.mp (hdet _ h1)


section pts
variable {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

omit [FiniteDimensional ℚ_[p] E'] in
theorem map_map_point_eq_map_inclusion (S' : Dom E' A) (x : S'.X) (M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))) :
    (M.map (mx S'.o).B).map (mx (S'.pt x)).B = M.map (mx (inc (S'.le x))).B := by
  rw [Matrix.map_map]
  congr 1
  funext y
  rw [Function.comp_apply, mx_B_mx_B_eq_comp, S'.pt_o]

theorem matrixLine_map_point_zero (S' : Dom E' A) (x : S'.X) (hs : S'.pt x S'.s = 0)
    (G G' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E'))) :
    ((1 - S'.sD) • G.map (xD S'.o) + S'.sD • G'.map (xD S'.o)).map (xD (S'.pt x)) =
      G.map (xD (inc (S'.le x))) := by
  ext i j
  simp [Dom.sD_pt, hs, xD_xD_eq_comp, S'.pt_o]

theorem matrixLine_map_point_one (S' : Dom E' A) (x : S'.X) (hs : S'.pt x S'.s = 1)
    (G G' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E'))) :
    ((1 - S'.sD) • G.map (xD S'.o) + S'.sD • G'.map (xD S'.o)).map (xD (S'.pt x)) =
      G'.map (xD (inc (S'.le x))) := by
  ext i j
  simp [Dom.sD_pt, hs, xD_xD_eq_comp, S'.pt_o]

omit [FiniteDimensional ℚ_[p] E'] in
theorem mapLat (B0 : Bas p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {h : E ≤ E'} (S' : Dom E' A)
    (hA' : Coef p (OE E')) {lam : Sg E → Fin n → ℕ} (d : Dat lam (inc h)) :
    (d.P.map (mx S'.o).B).map (iota p A) * d.γ.val.map (xD S'.o) =
      d.M.val.map (xD S'.o) * Del lam (S'.res h).o := by
  have e := congrArg (fun m => m.map (xD S'.o)) d.lat
  simp only [Matrix.map_mul] at e
  rw [Dat.map_xD_Del_eq_Del_comp, Matrix.map_map] at e
  rw [Matrix.map_map]
  change _ = _ * Del lam (S'.o.comp (inc h))
  convert e using 3
  funext y
  exact B0.N.iota_x _ _ S'.o hA' S'.coef y

omit [FiniteDimensional ℚ_[p] E'] in
theorem lineLat (B0 : Bas p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {h : E ≤ E'} (S' : Dom E' A)
    (hA' : Coef p (OE E')) {lam : Sg E → Fin n → ℕ} (δ δ' : Dat lam (inc h)) (hP : δ'.P = δ.P) :
    (δ.P.map (mx S'.o).B).map (iota p A) *
        ((1 - S'.sD) • δ.γ.val.map (xD S'.o) + S'.sD • δ'.γ.val.map (xD S'.o)) =
      ((1 - S'.sD) • δ.M.val.map (xD S'.o) + S'.sD • δ'.M.val.map (xD S'.o)) * Del lam (S'.res h).o := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mapLat B0 S' hA' δ, ← hP, mapLat B0 S' hA' δ',
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

omit [FiniteDimensional ℚ_[p] E'] in
theorem lineFix (S' : Dom E' A) (g : Γ p) (G G' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A))
    (hG : G.map (gD A g) = G) (hG' : G'.map (gD A g) = G') :
    ((1 - S'.sD) • G + S'.sD • G').map (gD A g) = (1 - S'.sD) • G + S'.sD • G' := by
  have b3 : gD A g S'.sD = S'.sD := by rw [Dom.sD, gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl
  ext i j
  have d1 := congrFun (congrFun hG i) j
  have d2 := congrFun (congrFun hG' i) j
  simp only [Matrix.map_apply] at d1 d2
  simp [Matrix.map_apply, map_add, map_mul, map_sub, d1, d2, b3]

end pts

end ArtinAllFieldsProofs.PolynomialMatrixLine
