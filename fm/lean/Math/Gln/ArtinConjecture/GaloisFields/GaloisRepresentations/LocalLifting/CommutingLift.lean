import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.QuadraticCharacter
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open ArtinGalois.Lift IsLocalRing

variable {n : ℕ}

theorem one_add_smul_idempotent_pow {R : Type} [CommRing R] {e : Matrix (Fin n) (Fin n) R} (he : e * e = e) (c : R) (k : ℕ) :
    (1 + (c - 1) • e) ^ k = 1 + (c ^ k - 1) • e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he]
    rw [add_assoc, ← add_smul, ← add_smul]
    congr 2; ring

section lift
variable {A : Type} [CommRing A] [IsLocalRing A] {J : Ideal A}

omit [IsLocalRing A] in
theorem matrix_mul_self_eq_zero_of_mem_sq_zero (hJJ : J * J = ⊥) {N : Matrix (Fin n) (Fin n) A} (hN : ∀ i j, N i j ∈ J) : N * N = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  have := Ideal.mul_mem_mul (hN a c) (hN c b)
  rwa [hJJ, Ideal.mem_bot] at this

omit [IsLocalRing A] in
theorem ent_of_map {N : Matrix (Fin n) (Fin n) A} (h : (Ideal.Quotient.mk J).mapMatrix N = 0) :
    ∀ i j, N i j ∈ J := fun i j => by
  have := congrFun (congrFun h i) j
  simpa [Ideal.Quotient.eq_zero_iff_mem] using this

omit [IsLocalRing A] in
theorem idem_lift (hJJ : J * J = ⊥) (e0 : Matrix (Fin n) (Fin n) (A ⧸ J)) (he0 : e0 * e0 = e0) :
    ∃ e : Matrix (Fin n) (Fin n) A, e * e = e ∧ (Ideal.Quotient.mk J).mapMatrix e = e0 := by
  choose s hs using Ideal.Quotient.mk_surjective (I := J)
  set f := e0.map s
  have hf : (Ideal.Quotient.mk J).mapMatrix f = e0 := by ext i j; simp [f, hs]
  have hN : ∀ i j, (f * f - f) i j ∈ J := ent_of_map (by rw [map_sub, map_mul, hf, he0, sub_self])
  refine ⟨3 * (f * f) - 2 * (f * f * f), ?_, ?_⟩
  · have h0 := matrix_mul_self_eq_zero_of_mem_sq_zero hJJ hN
    have e : (3 * (f * f) - 2 * (f * f * f)) * (3 * (f * f) - 2 * (f * f * f)) -
        (3 * (f * f) - 2 * (f * f * f)) = (f * f - f) * (f * f - f) * (4 * (f * f) - 4 * f - 3) := by
      noncomm_ring
    rw [h0, zero_mul] at e
    exact sub_eq_zero.1 e
  · simp only [map_sub, map_mul, map_ofNat, hf, he0]
    noncomm_ring

theorem unit_lift (hJ : J ≠ ⊤) {X : Matrix (Fin n) (Fin n) A}
    (h : IsUnit ((Ideal.Quotient.mk J).mapMatrix X)) : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  exact unit_of_mk hJ (by rw [RingHom.map_det]; exact h)

theorem comm_lift (hJ : J ≠ ⊤) {e : Matrix (Fin n) (Fin n) A} (he : e * e = e)
    (X0 : GL (Fin n) (A ⧸ J)) (hc : Commute ((Ideal.Quotient.mk J).mapMatrix e) X0.val) :
    ∃ Φ : GL (Fin n) A, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Φ = X0 ∧ Commute e Φ.val := by
  obtain ⟨M, hM⟩ := lift_gl hJ X0
  set V := e * M.val * e + (1 - e) * M.val * (1 - e) with hV
  have hmap : (Ideal.Quotient.mk J).mapMatrix V = X0.val := by
    have hMv : (Ideal.Quotient.mk J).mapMatrix M.val = X0.val := congrArg Units.val hM
    set e0 := (Ideal.Quotient.mk J).mapMatrix e
    have he0 : e0 * e0 = e0 := by rw [← map_mul, he]
    simp only [V, map_add, map_mul, map_sub, map_one, hMv]
    have c1 : e0 * X0.val = X0.val * e0 := hc.eq
    have h3 : e0 * X0.val * e0 = X0.val * e0 := by rw [c1, mul_assoc, he0]
    have h4 : e0 * X0.val * e0 + (1 - e0) * X0.val * (1 - e0) =
        X0.val + e0 * X0.val * e0 + e0 * X0.val * e0 - e0 * X0.val - X0.val * e0 := by noncomm_ring
    rw [h4, h3, c1]; abel
  obtain ⟨Φ, hΦ⟩ := unit_lift hJ (hmap ▸ X0.isUnit)
  refine ⟨Φ, Units.ext (by ext i j; simp [Matrix.GeneralLinearGroup.map, hΦ, ← hmap]), ?_⟩
  rw [hΦ, Commute, SemiconjBy, hV]
  simp only [mul_add, add_mul, ← mul_assoc, he]
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, he, one_mul, sub_self]
  rw [h1, mul_assoc (e * M.val) e e, he, mul_assoc _ (1 - e) e, h2]
  simp
end lift
end ArtinGaloisProofs.LocalAuxiliaryPrimes
