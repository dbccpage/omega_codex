import Mathlib
set_option autoImplicit false
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainMapImages

variable {R K : Type} [CommRing R] [Field K] (ρ : R →+* K)

theorem descent {ι : Type} (P : (ι → R) → Prop) (p0 : P 0) (padd : ∀ a b, P a → P b → P (a + b))
    (psmul : ∀ (r : R) a, P a → P (r • a)) (w : ι → R)
    (hw : (ρ ∘ w) ∈ Submodule.span K {x : ι → K | ∃ s, P s ∧ x = ρ ∘ s}) :
    ∃ b, ρ b ≠ 0 ∧ ∃ s, P s ∧ ∀ i, ρ (s i) = ρ b * ρ (w i) := by
  let k : Subfield K := Subfield.closure (Set.range ρ)
  have hk : ∀ r, ρ r ∈ k := fun r => Subfield.subset_closure ⟨r, rfl⟩
  have key : ∀ x ∈ Submodule.span K {x : ι → K | ∃ s, P s ∧ x = ρ ∘ s}, ∀ φ : K →ₗ[k] k,
      ∃ b, ρ b ≠ 0 ∧ ∃ s, P s ∧ ∀ i, ρ (s i) = ρ b * (φ (x i) : K) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      intro φ
      have h1 : ∀ i, (φ (ρ (s i)) : K) = ρ (s i) * (φ 1 : K) := fun i => by
        have := φ.map_smul (⟨ρ (s i), hk _⟩ : k) 1
        rw [Subfield.smul_def, smul_eq_mul, mul_one, smul_eq_mul] at this
        rw [this]; rfl
      obtain ⟨u, hu, v, hv, huv⟩ := Subfield.mem_closure_iff.1 (φ 1).2
      rw [← RingHom.coe_range, Subring.closure_eq] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      by_cases hb : ρ b = 0
      · refine ⟨1, by simp, 0, p0, fun i => ?_⟩
        rw [Function.comp_apply, h1, ← huv, hb]; simp
      · refine ⟨b, hb, a • s, psmul a s hs, fun i => ?_⟩
        rw [Function.comp_apply, h1, ← huv, Pi.smul_apply, smul_eq_mul, map_mul]
        field_simp
    | zero => exact fun φ => ⟨1, by simp, 0, p0, fun i => by simp⟩
    | add x z _ _ ihx ihz =>
      intro φ
      obtain ⟨b1, n1, s1, q1, e1⟩ := ihx φ
      obtain ⟨b2, n2, s2, q2, e2⟩ := ihz φ
      refine ⟨b1 * b2, by rw [map_mul]; exact mul_ne_zero n1 n2, b2 • s1 + b1 • s2,
        padd _ _ (psmul _ _ q1) (psmul _ _ q2), fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, e1, e2, AddMemClass.coe_add]
      ring
    | smul a x _ ih =>
      intro φ
      obtain ⟨b, n, s, q, e⟩ := ih (φ.comp (LinearMap.mulLeft k a))
      exact ⟨b, n, s, q, fun i => by simpa using e i⟩
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  obtain ⟨b, n, s, q, e⟩ := key _ hw φ
  refine ⟨b, n, s, q, fun i => ?_⟩
  rw [e i]
  congr 1
  exact congrArg Subtype.val (LinearMap.congr_fun hφ (⟨ρ (w i), hk _⟩ : k))

theorem pair_one {n m : ℕ} (W : Subalgebra K (Matrix (Fin n) (Fin n) K × Matrix (Fin m) (Fin m) K))
    (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) (hW : (A, 0) ∈ W) : (1, 0) ∈ W := by
  have c0 : A.charpoly.coeff 0 ≠ 0 := fun h => hA (by rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero])
  let Q : K[X] := 1 - Polynomial.C (A.charpoly.coeff 0)⁻¹ * A.charpoly
  have e1 : aeval A Q = 1 := by simp [Q, Matrix.aeval_self_charpoly]
  have e2 : aeval (0 : Matrix (Fin m) (Fin m) K) Q = 0 := by
    rw [← Polynomial.coeff_zero_eq_aeval_zero']
    simp [Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ c0]
  have : aeval (A, (0 : Matrix (Fin m) (Fin m) K)) Q ∈ W :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hW) (Polynomial.aeval_mem_adjoin_singleton _ _)
  rw [Polynomial.aeval_prod_apply, e1, e2] at this
  exact this

theorem kill {n m : ℕ} (d : Matrix (Fin m) (Fin n) R) (a1 : Matrix (Fin n) (Fin n) R) (a2 : Matrix (Fin m) (Fin m) R)
    (hc : d * a1 = a2 * d) (r0 : R) (hr : ρ r0 ≠ 0) (h1 : a1.map ρ = ρ r0 • 1) (h2 : a2.map ρ = 0) :
    ∃ u : R, ρ u ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ u) → d.map φ = 0 := by
  have hQ : ∀ Q : R[X], d * aeval a1 Q = aeval a2 Q * d := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C r => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial k r ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval a2), aeval_X, aeval_X, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, hc, Matrix.mul_assoc]
  refine ⟨(aeval a1 a2.charpoly).det, ?_, fun R' _ φ hu => ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have hs : (algebraMap K (Matrix (Fin n) (Fin n) K)).comp ρ =
        (ρ.mapMatrix).comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
      ext r i j
      simp [Matrix.algebraMap_matrix_apply, apply_ite ρ]
    have e : (aeval a1 a2.charpoly).map ρ = aeval (a1.map ρ) (a2.charpoly.map ρ) :=
      Polynomial.map_aeval_eq_aeval_map hs _ _
    rw [e, ← Matrix.charpoly_map, h1, h2, Matrix.charpoly_zero, map_pow, aeval_X, Matrix.det_pow, Matrix.det_smul,
      Matrix.det_one, mul_one]
    exact pow_ne_zero _ (pow_ne_zero _ hr)
  · have h0 := hQ a2.charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mul] at h0
    have h := congrArg (fun M => M.map φ) h0
    simp only [Matrix.map_mul, Matrix.map_zero φ (map_zero φ)] at h
    have hi : IsUnit ((aeval a1 a2.charpoly).map φ).det := by
      rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [← Matrix.mul_nonsing_inv_cancel_right ((aeval a1 a2.charpoly).map φ) (d.map φ) hi, h, Matrix.zero_mul]

end ArtinGaloisProofs.ChainMapImages
