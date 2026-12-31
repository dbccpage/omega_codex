import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.EmbeddingCompletedClosure

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem surjective_of_isometry_of_mem_range {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') (φ : G.CC →+* G'.CC) (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (hC : ∀ a, G'.io a ∈ Set.range φ) (hθ : ∀ l, G'.θ l ∈ Set.range φ) : Function.Surjective φ := by
  have hcl : IsClosed (Set.range φ) :=
    (AddMonoidHomClass.isometry_of_norm φ hφ).isClosedEmbedding.isClosed_range
  have hR : ((φ.fieldRange : Subfield G'.CC) : Set G'.CC) = Set.range φ := RingHom.coe_fieldRange φ
  have hsub : Subfield.closure ((G'.C' : Set G'.CC) ∪ Set.range G'.θ) ≤ φ.fieldRange := by
    rw [Subfield.closure_le, hR]
    rintro _ (hc | ⟨l, rfl⟩)
    · obtain ⟨a, rfl⟩ := (G'.memIffMemRangeEmbedding _).1 hc; exact hC a
    · exact hθ l
  have hFF : (G'.FF : Set G'.CC) ⊆ Set.range φ := by
    rw [G'.FF_eq]
    refine closure_minimal ?_ hcl
    rw [← hR]; exact hsub
  have hrg : ∀ s, isAlgebraicOverSubfield G'.FF s → s ∈ Set.range φ := by
    rintro s ⟨q, hq0, hqc, hqs⟩
    have hl : q ∈ Polynomial.lifts φ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact hFF (hqc n)
    obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).mp hl
    have hq'0 : q' ≠ 0 := by rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
    have hr := Splits.mem_range_of_isRoot (IsAlgClosed.splits q') hq'0 (i := φ)
      (by rw [hq']; exact hqs)
    exact RingHom.mem_range.1 hr
  have hall : Set.range φ = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← G'.dense, ← hcl.closure_eq]; exact closure_mono hrg
  intro c
  have hc : c ∈ Set.range φ := by rw [hall]; trivial
  exact hc

theorem exists_isometric_embedding_linear : ∀ (g g' : ℕ) (G : GaussField₂ p g) (G' : GaussField₂ p g') (σ : padicAbsGaloisGroup p)
    (N : Matrix (Fin g') (Fin g) ℂ_[p]) (N' : Matrix (Fin g) (Fin g') ℂ_[p]),
    (∀ l k, ‖N l k‖ ≤ 1) → (∀ k l, ‖N' k l‖ ≤ 1) → N' * N = 1 →
    ∃ φ : G.CC →+* G'.CC, (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (G.io a) = G'.io (σ • a)) ∧
      (∀ k, φ (G.θ k) = ∑ l, G'.θ l * G'.io (N l k)) ∧ (N * N' = 1 → Function.Surjective φ) := by
  intro g g' G G' σ N N' hN hN' h
  obtain ⟨φ, hφ, hP⟩ := emb_R G G' σ N N' hN hN' h
  have hio : ∀ a, φ (G.io a) = G'.io (σ • a) := fun a => by
    have := hP (MvPolynomial.C a)
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C] at this
    rw [this, padicAbsGalois_smul_def]; rfl
  have hθ : ∀ k, φ (G.θ k) = ∑ l, G'.θ l * G'.io (N l k) := fun k => by
    have := hP (MvPolynomial.X k)
    rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
    exact this
  have hinv : ∀ a : ℂ_[p], σ • σ⁻¹ • a = a := fun a => by
    have e : (σ * σ⁻¹) • a = σ • σ⁻¹ • a := mul_smul σ σ⁻¹ a
    rw [← e, mul_inv_cancel]
    exact one_smul (padicAbsGaloisGroup p) a
  refine ⟨φ, hφ, hio, hθ, fun h2 => surjective_of_isometry_of_mem_range G G' φ hφ (fun a => ⟨G.io (σ⁻¹ • a), by
    rw [hio, hinv]⟩) fun l => ⟨∑ k, G.θ k * G.io (σ⁻¹ • N' k l), ?_⟩⟩
  have e1 : ∀ x, φ (G.θ x * G.io (σ⁻¹ • N' x l)) = ∑ m, G'.θ m * G'.io (N m x * N' x l) := by
    intro x
    rw [map_mul, hθ, hio, hinv, Finset.sum_mul]
    simp only [mul_assoc, map_mul]
  rw [map_sum, Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
  have e2 : ∀ m, ∑ x, G'.θ m * G'.io (N m x * N' x l) = G'.θ m * G'.io ((N * N') m l) := by
    intro m; rw [← Finset.mul_sum, ← map_sum, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun m _ => e2 m, h2]
  rw [Finset.sum_eq_single l]
  · simp [Matrix.one_apply]
  · intro m _ hm; simp [Matrix.one_apply_ne hm]
  · simp

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
