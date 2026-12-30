import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitParametrisation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.Coordinates
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem sig_sig (z : Q.x.K) : Q.σ (Q.σ z) = z := by
  rw [← re_im Q z, sig_ab, map_sub, map_mul, conj_embedding_eq, conj_embedding_eq, sig_delta]; ring

theorem conjMatrix_mul_eq₂ {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.mul_apply]

theorem conjMatrix_one_eq_one {n : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  ext i j; simp [QL.entrywiseConjugate, Matrix.one_apply]

theorem conjMatrix_conjMatrix₄ {n : ℕ} (A : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (Q.entrywiseConjugate A) = A := by
  ext i j; simp [QL.entrywiseConjugate, sig_sig]

theorem conjMatrix_smul_eq {n : ℕ} (c : Q.x.K) (A : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (c • A) = Q.σ c • Q.entrywiseConjugate A := by
  ext i j; simp [QL.entrywiseConjugate]

theorem act_act {n : ℕ} (s g h : Matrix (Fin n) (Fin n) Q.x.K) : Q.act (Q.act s g) h = Q.act s (g * h) := by
  unfold QL.act
  rw [conjMatrix_mul_eq₂, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem act_one' {n : ℕ} (s : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s 1 = s := by
  unfold QL.act; rw [inv_one, conjMatrix_one_eq_one, Matrix.one_mul, Matrix.mul_one]

theorem act_cont {n : ℕ} (N : Matrix (Fin n) (Fin n) Q.x.K) : Continuous fun s : Matrix (Fin n) (Fin n) Q.x.K => Q.act s N :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem mem_symmetricSpace_of_act {n : ℕ} (s N : Matrix (Fin n) (Fin n) Q.x.K) (hN : IsUnit N.det) (h : Q.InLocalSymmetricSpace (Q.act s N)) : Q.InLocalSymmetricSpace s := by
  unfold QL.InLocalSymmetricSpace QL.act at *
  have hb : Q.entrywiseConjugate N⁻¹ * Q.entrywiseConjugate N = 1 := by rw [← conjMatrix_mul_eq₂, Matrix.nonsing_inv_mul _ hN, conjMatrix_one_eq_one]
  rw [conjMatrix_mul_eq₂, conjMatrix_mul_eq₂, conjMatrix_conjMatrix₄] at h
  have e : N⁻¹ * s * Q.entrywiseConjugate N * (Q.entrywiseConjugate N⁻¹ * Q.entrywiseConjugate s * N) = N⁻¹ * (s * Q.entrywiseConjugate s) * N := by
    have : Q.entrywiseConjugate N * Q.entrywiseConjugate N⁻¹ = 1 := by rw [← conjMatrix_mul_eq₂, Matrix.mul_nonsing_inv _ hN, conjMatrix_one_eq_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.entrywiseConjugate N), this, Matrix.one_mul]
  rw [e] at h
  have h2 : N * (N⁻¹ * (s * Q.entrywiseConjugate s) * N) * N⁻¹ = N * 1 * N⁻¹ := by rw [h]
  rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hN] at h2
  rw [← h2]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hN, Matrix.one_mul, Matrix.mul_assoc (s * Q.entrywiseConjugate s) N N⁻¹,
    Matrix.mul_nonsing_inv _ hN, Matrix.mul_one]

theorem test_tr {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    (N : Matrix (Fin n) (Fin n) Q.x.K) (hN : IsUnit N.det) : Q.Test ω (fun s => Φ (Q.act s N)) := by
  obtain ⟨h1, ⟨V, hV, h2⟩, h3, h4⟩ := hΦ
  refine ⟨fun s hs => h1 _ fun h => hs (mem_symmetricSpace_of_act Q s N hN h), ?_, ?_, ?_⟩
  · refine ⟨(fun h => N⁻¹ * h * N) ⁻¹' V, ?_, fun s h hh => ?_⟩
    · have c : Continuous fun h : Matrix (Fin n) (Fin n) Q.x.K => N⁻¹ * h * N :=
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      have e : N⁻¹ * 1 * N = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hN]
      exact c.continuousAt.preimage_mem_nhds (by rw [e]; exact hV)
    · show Φ (Q.act (Q.act s h) N) = Φ (Q.act s N)
      rw [act_act, ← h2 (Q.act s N) _ hh, act_act]
      congr 2
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hN, Matrix.one_mul]
  · let H : Matrix (Fin n) (Fin n) Q.x.K ≃ₜ Matrix (Fin n) (Fin n) Q.x.K :=
      { toFun := fun s => Q.act s N
        invFun := fun s => Q.act s N⁻¹
        left_inv := fun s => by
          show Q.act (Q.act s N) N⁻¹ = s
          rw [act_act, Matrix.mul_nonsing_inv _ hN, act_one']
        right_inv := fun s => by
          show Q.act (Q.act s N⁻¹) N = s
          rw [act_act, Matrix.nonsing_inv_mul _ hN, act_one']
        continuous_toFun := act_cont Q N
        continuous_invFun := act_cont Q N⁻¹ }
    exact h3.comp_homeomorph H
  · intro z s
    show Φ (Q.act (Q.act s ((z : Q.x.K) • 1)) N) = (ω z : ℂ) * Φ (Q.act s N)
    rw [act_act, ← h4 z (Q.act s N), act_act]
    congr 2
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
