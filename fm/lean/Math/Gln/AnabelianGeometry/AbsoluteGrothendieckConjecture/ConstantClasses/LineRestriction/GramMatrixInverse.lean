import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open Matrix
noncomputable section

structure multUltrametricNorm {Λ : Type} [CommRing Λ] (n : Λ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ n x
  mul : ∀ x y, n (x * y) = n x * n y
  add : ∀ x y, n (x + y) ≤ max (n x) (n y)
  zero : n 0 = 0
  one : n 1 = 1
  pos : ∀ x, x ≠ 0 → 0 < n x

variable {Λ : Type} [CommRing Λ] {n : Λ → ℝ} {m : ℕ}

theorem ultrametricNorm_sum_le (hn : multUltrametricNorm n) {ι : Type} (s : Finset ι) (f : ι → Λ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, n (f i) ≤ M) : n (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hn.zero, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hn.add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem norm_matrix_mul_apply_le_mul (hn : multUltrametricNorm n) {A B : Matrix (Fin m) (Fin m) Λ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, n (A i j) ≤ a) (hB : ∀ i j, n (B i j) ≤ b) (i j : Fin m) : n ((A * B) i j) ≤ a * b := by
  rw [Matrix.mul_apply]
  refine ultrametricNorm_sum_le hn _ _ (mul_nonneg ha hb) fun k _ => ?_
  rw [hn.mul]
  exact mul_le_mul (hA _ _) (hB _ _) (hn.nn _) ha

theorem norm_sum_mul_le_of_adjugate_bound (hn : multUltrametricNorm n) {V G : Matrix (Fin m) (Fin m) Λ} {q : Λ} (hV : V.det ≠ 0) (hq : q ≠ 0)
    (hP : ∀ k j, n q * n ((V.adjugate * G) k j) ≤ n V.det) {B : ℝ} (hB : 0 ≤ B) (u : Fin m → Λ)
    (hu : ∀ l, n (∑ i, V i l * u i) ≤ B * n q) (j : Fin m) : n (∑ k, G k j * u k) ≤ B := by
  have h1 : V * (V.adjugate * G) = V.det • G := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have h2 : V.det * ∑ k, G k j * u k = ∑ l, (V.adjugate * G) l j * ∑ i, V i l * u i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := congrFun (congrFun h1 i) j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h3
    rw [← mul_assoc, ← h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h4 : n (V.det * ∑ k, G k j * u k) ≤ n V.det * B := by
    rw [h2]
    refine ultrametricNorm_sum_le hn _ _ (mul_nonneg (hn.nn _) hB) fun l _ => ?_
    rw [hn.mul]
    calc _ ≤ n ((V.adjugate * G) l j) * (B * n q) := mul_le_mul_of_nonneg_left (hu l) (hn.nn _)
      _ = n q * n ((V.adjugate * G) l j) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hP l j) hB
  rw [hn.mul] at h4
  exact le_of_mul_le_mul_left h4 (hn.pos _ hV)

theorem matrix_mul_left_cancel_of_det_ne_zero [IsDomain Λ] {A X Y : Matrix (Fin m) (Fin m) Λ} (hA : A.det ≠ 0) (h : A * X = A * Y) : X = Y := by
  have h1 : A.det • X = A.det • Y := by
    have h2 := congrArg (A.adjugate * ·) h
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h2
    exact h2
  ext i j
  have h3 := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h3
  exact mul_left_cancel₀ hA h3

theorem norm_gram_inverse_apply_le [IsDomain Λ] (hn : multUltrametricNorm n) (σ : Λ →+* Λ) (hσ : ∀ x, n (σ x) = n x)
    {V g gi Gi : Matrix (Fin m) (Fin m) Λ} {q : Λ} (hV : V.det ≠ 0) (hq : q ≠ 0) (hg : gi * g = 1)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG : ∀ i k, n ((Vᵀ * g * V.map σ).adjugate i k) * n q ^ 2 ≤ A * n (Vᵀ * g * V.map σ).det)
    (hQ : ∀ i k, n ((Gi * V) i k) ≤ C * n q) (i j : Fin m) :
    n ((Gi.map σ * gi * Giᵀ) i j) ≤ C ^ 2 * A := by
  set G := Vᵀ * g * V.map σ with hGd
  have hqp := hn.pos q hq
  have hg0 : g.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hg
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hσV : (V.map σ).det ≠ 0 := by
    intro h0
    have h1 := hσ V.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h0, hn.zero] at h1
    exact (hn.pos _ hV).ne h1
  have hD : G.det ≠ 0 := by
    rw [hGd, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hV hg0) hσV
  have h1 : g * (V.map σ * G.adjugate * Vᵀ) = G.det • (1 : Matrix (Fin m) (Fin m) Λ) := by
    refine matrix_mul_left_cancel_of_det_ne_zero (A := Vᵀ) (by rwa [Matrix.det_transpose]) ?_
    calc Vᵀ * (g * (V.map σ * G.adjugate * Vᵀ)) = G * G.adjugate * Vᵀ := by
          simp only [hGd, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have h2 : V.map σ * G.adjugate * Vᵀ = G.det • gi := by
    have h3 := congrArg (gi * ·) h1
    simp only [Matrix.mul_smul, Matrix.mul_one] at h3
    rw [← h3, ← Matrix.mul_assoc gi, hg, Matrix.one_mul]
  have h4 : (Gi * V).map σ * G.adjugate * (Gi * V)ᵀ = G.det • (Gi.map σ * gi * Giᵀ) := by
    rw [Matrix.map_mul, Matrix.transpose_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h2]
    simp only [Matrix.mul_assoc]
  have hCq : 0 ≤ C * n q := mul_nonneg hC hqp.le
  have hb : 0 ≤ A * n G.det / n q ^ 2 := div_nonneg (mul_nonneg hA (hn.nn _)) (by positivity)
  have h5 := norm_matrix_mul_apply_le_mul hn (mul_nonneg hCq hb) hCq
    (norm_matrix_mul_apply_le_mul hn (A := (Gi * V).map σ) (B := G.adjugate) hCq hb
      (fun i j => by rw [Matrix.map_apply, hσ]; exact hQ i j)
      (fun i j => (le_div_iff₀ (by positivity)).2 (hG i j)))
    (B := (Gi * V)ᵀ) (fun i j => hQ j i) i j
  rw [h4, Matrix.smul_apply, smul_eq_mul, hn.mul] at h5
  refine le_of_mul_le_mul_left (h5.trans (le_of_eq ?_)) (hn.pos _ hD)
  field_simp

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
