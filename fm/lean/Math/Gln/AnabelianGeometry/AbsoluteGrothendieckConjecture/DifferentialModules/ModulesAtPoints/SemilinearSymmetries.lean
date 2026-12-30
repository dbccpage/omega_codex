import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ModulesAtPoints.IdempotentFrames

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

section Alg
variable {CC : Type} [Field CC] {A : Type} [CommRing A] [Algebra CC A] {k r : ℕ}

structure isSemilinearSymmetryMatrix (D : Derivation CC A A) (τ : A →+* A) (v : A) (E M J : Matrix (Fin k) (Fin k) A) : Prop where
  tD : ∀ y, τ (D y) = v * D (τ y)
  je : E * J * E.map τ = J * E.map τ
  ji : ∃ J' : Matrix (Fin k) (Fin k) A, J' * J * E.map τ = E.map τ
  jc : J * (E.map D + M * E).map τ = v • ((J * E.map τ).map D + M * (J * E.map τ))

theorem map_D_map_tau_eq_smul (D : Derivation CC A A) (τ : A →+* A) (v : A) (h : ∀ y, τ (D y) = v * D (τ y)) {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) A) : (X.map D).map τ = v • (X.map τ).map D := by
  ext i j
  simp [h]

theorem matrix_map_ringHom_add {B : Type} [CommRing B] (τ : A →+* B) {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) A) :
    (X + Y).map τ = X.map τ + Y.map τ := Matrix.map_add τ (map_add τ) X Y

theorem matrix_map_ringHom_one {B : Type} [CommRing B] (τ : A →+* B) {a : ℕ} :
    (1 : Matrix (Fin a) (Fin a) A).map τ = 1 := Matrix.map_one τ (map_zero τ) (map_one τ)

theorem sym_mat (D : Derivation CC A A) (τ : A →+* A) (v : A) (E M J : Matrix (Fin k) (Fin k) A)
    (b : Matrix (Fin k) (Fin r) A) (c : Matrix (Fin r) (Fin k) A) (hcb : c * b = 1) (hbc : b * c = E)
    (hE : E * (E.map D + M * E) = E.map D + M * E) (h : isSemilinearSymmetryMatrix D τ v E M J) :
    IsUnit (c * (J * b.map τ)).det ∧
    c * (J * b.map τ) * (c * (b.map D + M * b)).map τ =
      v • ((c * (J * b.map τ)).map D + c * (b.map D + M * b) * (c * (J * b.map τ))) := by
  have hb : E * b = b := idempotent_mul_frame_eq b c E hcb hbc
  have hi : E * E = E := by rw [← hbc, ← Matrix.mul_assoc, hbc, hb, hbc]
  have htb : E.map τ * b.map τ = b.map τ := by rw [← Matrix.map_mul, hb]
  have hb' : E * (J * b.map τ) = J * b.map τ := by
    rw [← htb, ← Matrix.mul_assoc J, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.je]
  obtain ⟨J', hJ'⟩ := h.ji
  refine ⟨det_of_left b _ c (c.map τ * J') E hbc hb' ?_, ?_⟩
  · rw [← htb, Matrix.mul_assoc, ← Matrix.mul_assoc J', ← Matrix.mul_assoc (J' * J), hJ', htb,
      ← Matrix.map_mul, hcb, matrix_map_ringHom_one]
  · rw [frame_change_connection_identity D b _ c E M hcb hbc hb', ← Matrix.mul_smul, Matrix.mul_assoc c]
    congr 1
    have h1 : b * (c * (b.map D + M * b)) = (E.map D + M * E) * b + E * b.map D := by
      rw [← Matrix.mul_assoc, hbc, idempotent_mul_connection_frame D b E M hb hi hE, connection_frame_eq_mul_add_of_mul_eq D b E M hb]
    have h2 : J * b.map τ = J * E.map τ * b.map τ := by rw [Matrix.mul_assoc, htb]
    rw [Matrix.mul_assoc J, ← Matrix.map_mul, h1, matrix_map_ringHom_add, Matrix.map_mul, Matrix.map_mul, Matrix.mul_add,
      ← Matrix.mul_assoc, h.jc, map_D_map_tau_eq_smul D τ v h.tD, h2, matrix_map_derivation_mul₂ D (J * E.map τ)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, smul_add, Matrix.mul_assoc]
    abel
end Alg

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r k : ℕ}

def symmetryOfMatrixIdentity (y : Point CC μ0 r) (σ : CC ≃+* CC) (v : CC) (τ : y.Ψ →+* y.Ψ) (h1 : ∀ f, ‖τ f‖ = ‖f‖)
    (h2 : ∀ c, τ (algebraMap CC y.Ψ c) = algebraMap CC y.Ψ (σ c))
    (h3 : ∀ f, τ (y.D f) = algebraMap CC y.Ψ v * y.D (τ f)) (J : Matrix (Fin r) (Fin r) y.Ψ)
    (h4 : IsUnit J.det) (h5 : J * y.A.map τ = algebraMap CC y.Ψ v • (J.map y.D + y.A * J)) : Sym y σ v where
  τ := τ
  τ_norm := h1
  tau_algebraMap := h2
  J := J
  J_unit := h4
  comm w := by
    have e1 : (fun i => τ (y.na w i)) =
        algebraMap CC y.Ψ v • (fun i => y.D (τ (w i))) + (y.A.map τ).mulVec fun i => τ (w i) := by
      funext i
      change τ (y.D (w i) + y.A.mulVec w i) = _
      rw [map_add, h3, RingHom.map_mulVec]
      rfl
    have e2 : y.na (J.mulVec fun i => τ (w i)) = (J.map y.D).mulVec (fun i => τ (w i)) +
        J.mulVec (fun i => y.D (τ (w i))) + y.A.mulVec (J.mulVec fun i => τ (w i)) := by
      rw [← derivation_mulVec_leibniz]
      rfl
    rw [e1, e2, Matrix.mulVec_add, Matrix.mulVec_mulVec, h5, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Matrix.add_mulVec, ← smul_add, algebraMap_smul]
    congr 1
    abel

theorem exists_gauge_map_frame_connection (y : Point CC μ0 r) (b : Matrix (Fin k) (Fin r) y.Ψ) (c : Matrix (Fin r) (Fin k) y.Ψ)
    (E M : Matrix (Fin k) (Fin k) y.Ψ) (hA : y.A = c * (b.map y.D + M * b)) (hcb : c * b = 1) (hbc : b * c = E)
    (hE : E * (E.map y.D + M * E) = E.map y.D + M * E) {R : Type} [CommRing R] (φ : R →+* y.Ψ) (DR : R → R)
    (hD : ∀ t, φ (DR t) = y.D (φ t)) (b0 : Matrix (Fin k) (Fin r) R) (c0 : Matrix (Fin r) (Fin k) R)
    (M0 : Matrix (Fin k) (Fin k) R) (hcb0 : c0 * b0 = 1) (hbc0 : (b0 * c0).map φ = E) (hM : M0.map φ = M) :
    ∃ B, y.Gauge B ((c0 * (b0.map DR + M0 * b0)).map φ) := by
  have h1 : c0.map φ * b0.map φ = 1 := by rw [← Matrix.map_mul, hcb0, matrix_map_ringHom_one]
  have h2 : b0.map φ * c0.map φ = E := by rw [← Matrix.map_mul, hbc0]
  have h3 := idempotent_mul_frame_eq _ _ E h1 h2
  have hi : E * E = E := by rw [← hbc, ← Matrix.mul_assoc, hbc, idempotent_mul_frame_eq b c E hcb hbc, hbc]
  have h4 : (b0.map DR).map φ = (b0.map φ).map y.D := by
    ext i j
    exact hD _
  refine ⟨_, gauge_of_frame_change y b (b0.map φ) c E M _ hA hcb hbc h3 ?_ (det_of_left b _ c _ E hbc h3 h1)⟩
  rw [Matrix.map_mul, matrix_map_ringHom_add, Matrix.map_mul, h4, hM, ← Matrix.mul_assoc, h2, idempotent_mul_connection_frame y.D _ E M h3 hi hE]

theorem exists_frame_of_map_idempotent {R F : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CommRing F] [CharZero F]
    (φ : R →+* F) (hφ : Function.Injective φ) (e : Matrix (Fin k) (Fin k) R)
    (he : e.map φ * e.map φ = e.map φ) (ht : (e.map φ).trace = (r : F)) :
    ∃ (b : Matrix (Fin k) (Fin r) R) (c : Matrix (Fin r) (Fin k) R), c * b = 1 ∧ b * c = e := by
  haveI : CharZero R := RingHom.charZero φ
  refine exists_frame_of_idempotent_of_trace e (Matrix.map_injective hφ ?_) (hφ ?_)
  · change (e * e).map φ = e.map φ
    rw [Matrix.map_mul, he]
  · rw [map_natCast, ← ht]
    simp [Matrix.trace]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
