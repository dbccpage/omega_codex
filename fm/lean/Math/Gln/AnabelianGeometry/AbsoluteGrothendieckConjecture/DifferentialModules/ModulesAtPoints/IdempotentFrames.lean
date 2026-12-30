import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Defs

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

theorem exists_frame_of_idempotent_of_trace {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] {k r : ℕ}
    (e : Matrix (Fin k) (Fin k) R) (he : e * e = e) (ht : e.trace = (r : R)) :
    ∃ (b : Matrix (Fin k) (Fin r) R) (c : Matrix (Fin r) (Fin k) R), c * b = 1 ∧ b * c = e := by
  classical
  set f : (Fin k → R) →ₗ[R] (Fin k → R) := Matrix.toLin' e with hf
  obtain ⟨n, bs⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin k)) (LinearMap.range f)
  have hff : ∀ y ∈ LinearMap.range f, f y = y := by
    rintro _ ⟨x, rfl⟩
    simp only [hf, Matrix.toLin'_apply, Matrix.mulVec_mulVec, he]
  let B : (Fin n → R) →ₗ[R] (Fin k → R) := (LinearMap.range f).subtype ∘ₗ bs.equivFun.symm.toLinearMap
  let C : (Fin k → R) →ₗ[R] (Fin n → R) := bs.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hCB : C ∘ₗ B = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have h1 : f.rangeRestrict ((bs.equivFun.symm x : LinearMap.range f) : Fin k → R) = bs.equivFun.symm x :=
      Subtype.ext (by rw [LinearMap.codRestrict_apply]; exact hff _ (bs.equivFun.symm x).2)
    simp only [C, B, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype, h1,
      LinearEquiv.apply_symm_apply, LinearMap.id_apply]
  have hBC : B ∘ₗ C = f := by
    refine LinearMap.ext fun x => ?_
    simp only [C, B, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
      LinearEquiv.symm_apply_apply, LinearMap.codRestrict_apply]
  have hb1 : LinearMap.toMatrix' C * LinearMap.toMatrix' B = 1 := by
    rw [← LinearMap.toMatrix'_comp, hCB, LinearMap.toMatrix'_id]
  have hb2 : LinearMap.toMatrix' B * LinearMap.toMatrix' C = e := by
    rw [← LinearMap.toMatrix'_comp, hBC, hf, LinearMap.toMatrix'_toLin']
  have hn : n = r := by
    have h3 : e.trace = (n : R) := by
      rw [← hb2, Matrix.trace_mul_comm, hb1, Matrix.trace_one, Fintype.card_fin]
    rw [h3] at ht
    exact_mod_cast ht
  subst hn
  exact ⟨_, _, hb1, hb2⟩

section Der
variable {CC : Type} [Field CC] {A : Type} [CommRing A] [Algebra CC A]

theorem matrix_map_derivation_mul₂ (D : Derivation CC A A) {a b c : ℕ} (X : Matrix (Fin a) (Fin b) A)
    (Y : Matrix (Fin b) (Fin c) A) : (X * Y).map D = X.map D * Y + X * Y.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem matrix_map_derivation_add (D : Derivation CC A A) {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) A) :
    (X + Y).map D = X.map D + Y.map D := Matrix.map_add D (map_add D) X Y

theorem matrix_map_derivation_one (D : Derivation CC A A) {a : ℕ} : (1 : Matrix (Fin a) (Fin a) A).map D = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp

theorem derivation_mulVec_leibniz (D : Derivation CC A A) {a b : ℕ} (X : Matrix (Fin a) (Fin b) A) (w : Fin b → A) :
    (fun i => D (X.mulVec w i)) = (X.map D).mulVec w + X.mulVec fun i => D (w i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem frame_change_connection_identity (D : Derivation CC A A) {k r : ℕ} (b b' : Matrix (Fin k) (Fin r) A) (c : Matrix (Fin r) (Fin k) A)
    (E M : Matrix (Fin k) (Fin k) A) (hcb : c * b = 1) (hbc : b * c = E) (hb' : E * b' = b') :
    (c * b').map D + c * (b.map D + M * b) * (c * b') = c * (b'.map D + M * b') := by
  have h1 : c.map D * b + c * b.map D = 0 := by rw [← matrix_map_derivation_mul₂, hcb, matrix_map_derivation_one]
  have h2 : b * (c * b') = b' := by rw [← Matrix.mul_assoc, hbc, hb']
  have h4 : c.map D * b' = c.map D * b * (c * b') := by rw [Matrix.mul_assoc, h2]
  have key : c.map D * b' + c * (b.map D + M * b) * (c * b') =
      (c.map D * b + c * b.map D) * (c * b') + c * (M * (b * (c * b'))) := by
    rw [h4]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  rw [h1, h2, Matrix.zero_mul, zero_add] at key
  rw [matrix_map_derivation_mul₂, add_right_comm, key, Matrix.mul_add c (b'.map D), add_comm]

theorem connection_frame_eq_mul_add_of_mul_eq (D : Derivation CC A A) {k r : ℕ} (b : Matrix (Fin k) (Fin r) A)
    (E M : Matrix (Fin k) (Fin k) A) (hb : E * b = b) :
    b.map D + M * b = (E.map D + M * E) * b + E * b.map D := by
  have h := matrix_map_derivation_mul₂ D E b
  rw [hb] at h
  rw [Matrix.add_mul, Matrix.mul_assoc, hb, add_right_comm, ← h]

theorem idempotent_mul_connection_frame (D : Derivation CC A A) {k r : ℕ} (b : Matrix (Fin k) (Fin r) A)
    (E M : Matrix (Fin k) (Fin k) A) (hb : E * b = b) (hi : E * E = E)
    (hE : E * (E.map D + M * E) = E.map D + M * E) : E * (b.map D + M * b) = b.map D + M * b := by
  rw [connection_frame_eq_mul_add_of_mul_eq D b E M hb, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, hi]
end Der

theorem det_of_left {F : Type} [CommRing F] {k r : ℕ} (b b' : Matrix (Fin k) (Fin r) F)
    (c c' : Matrix (Fin r) (Fin k) F) (E : Matrix (Fin k) (Fin k) F) (hbc : b * c = E) (hb' : E * b' = b')
    (hc' : c' * b' = 1) : IsUnit (c * b').det := by
  refine Matrix.isUnit_det_of_left_inverse (B := c' * b) ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, hbc, hb', hc']

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem gauge_of_frame_change (y : Point CC μ0 r) {k : ℕ} (b b' : Matrix (Fin k) (Fin r) y.Ψ) (c : Matrix (Fin r) (Fin k) y.Ψ)
    (E M : Matrix (Fin k) (Fin k) y.Ψ) (A' : Matrix (Fin r) (Fin r) y.Ψ)
    (hA : y.A = c * (b.map y.D + M * b)) (hcb : c * b = 1) (hbc : b * c = E)
    (hb' : E * b' = b') (hY : b'.map y.D + M * b' = b' * A')
    (hdet : IsUnit (c * b').det) : y.Gauge (c * b') A' := by
  refine ⟨hdet, ?_⟩
  rw [hA, frame_change_connection_identity y.D b b' c E M hcb hbc hb', hY, Matrix.mul_assoc]

theorem idempotent_mul_frame_eq {F : Type} [CommRing F] {k r : ℕ} (b : Matrix (Fin k) (Fin r) F) (c : Matrix (Fin r) (Fin k) F)
    (E : Matrix (Fin k) (Fin k) F) (hcb : c * b = 1) (hbc : b * c = E) : E * b = b := by
  rw [← hbc, Matrix.mul_assoc, hcb, Matrix.mul_one]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
