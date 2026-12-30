import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.IsometryGluing

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.W71.GaussFieldEmbeddings

variable {p : ℕ} [Fact p.Prime]

theorem exists_isometric_extension_linear_in_theta : ∀ (g g' : ℕ) (G : GaussField₂ p g) (G' : GaussField₂ p g') (σ : padicAbsGaloisGroup p)
    (N : Matrix (Fin g') (Fin g) ℂ_[p]) (N' : Matrix (Fin g) (Fin g') ℂ_[p]),
    (∀ l k, ‖N l k‖ ≤ 1) → (∀ k l, ‖N' k l‖ ≤ 1) → N' * N = 1 →
    ∀ (g0 : ℕ) (G0 : GaussField₂ p g0) (ι : Fin g0 ↪ Fin g) (ψ : G0.CC →+* G.CC) (φ0 : G0.CC →+* G'.CC),
      (∀ a, ‖ψ a‖ = ‖a‖) → (∀ a, ψ (G0.io a) = G.io a) → (∀ j, ψ (G0.θ j) = G.θ (ι j)) →
      (∀ a, ‖φ0 a‖ = ‖a‖) → (∀ a, φ0 (G0.io a) = G'.io (σ • a)) →
      (∀ j, φ0 (G0.θ j) = ∑ l, G'.θ l * G'.io (N l (ι j))) →
      ∃ φ : G.CC →+* G'.CC, (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (ψ a) = φ0 a) ∧
        (∀ k, φ (G.θ k) = ∑ l, G'.θ l * G'.io (N l k)) ∧ (N * N' = 1 → Function.Surjective φ) := by
  classical
  intro g g' G G' σ N N' hN hN' h g0 G0 ι ψ φ0 hψ hψio hψθ hφ0 hφio hφθ
  obtain ⟨r, e, he, hre⟩ : ∃ (r : ℕ) (e : Fin r → Fin g), Function.Injective e ∧
      ∀ k, k ∈ Set.range e ↔ k ∉ Set.range ι := by
    let I : Finset (Fin g) := Finset.univ.filter fun k => k ∉ Set.range ι
    refine ⟨I.card, I.orderEmbOfFin rfl, (I.orderEmbOfFin rfl).injective, fun k => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simp [I]
  have hι : ∀ j, ι j ∉ Set.range e := fun j hj => (hre _).1 hj ⟨j, rfl⟩
  have h1 := gh_side G.norm_p G0 G.io G.io_norm G.θ (norm_eval2_theta_eq_coeffSupNormCp G) ι e he hι ψ hψ hψio hψθ
  have h2 := gh_side G'.norm_p G0 (G'.io.comp (galoisExtendCompletion σ))
    (fun a => by rw [RingHom.comp_apply, G'.io_norm]; exact galoisExtendCompletion_norm σ a) (thetaLinearCombination G' N)
    (norm_eval2_twist_thetaLinearCombination G G' σ N N' hN hN' h) ι e he hι φ0 hφ0 hφio hφθ
  have hu : Function.Injective (MvPolynomial.eval₂Hom ψ (G.θ ∘ e)) := by
    rw [injective_iff_map_eq_zero]; intro a ha
    apply eq_zero_of_mvPolynomialGaussNorm_eq_zero₂; rw [← h1, ← MvPolynomial.coe_eval₂Hom, ha, norm_zero]
  obtain ⟨φ, hφ, hP⟩ := gh_glue G G' (MvPolynomial.eval₂Hom ψ (G.θ ∘ e))
    (MvPolynomial.eval₂Hom φ0 (thetaLinearCombination G' N ∘ e)) hu (fun a => (h2 a).trans (h1 a).symm)
    (fun c => ⟨MvPolynomial.C (G0.io c), by rw [MvPolynomial.eval₂Hom_C, hψio]⟩)
    (fun k => by
      by_cases hk : k ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hk
        exact ⟨MvPolynomial.C (G0.θ j), by rw [MvPolynomial.eval₂Hom_C, hψθ]⟩
      · obtain ⟨i, rfl⟩ := (hre k).2 hk
        exact ⟨MvPolynomial.X i, by rw [MvPolynomial.eval₂Hom_X']; rfl⟩)
  have hc : ∀ a, φ (ψ a) = φ0 a := fun a => by
    have := hP (MvPolynomial.C a)
    rwa [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C] at this
  have hio : ∀ a, φ (G.io a) = G'.io (σ • a) := fun a => by rw [← hψio, hc, hφio]
  have hθ : ∀ k, φ (G.θ k) = ∑ l, G'.θ l * G'.io (N l k) := fun k => by
    by_cases hk : k ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hk
      rw [← hψθ, hc, hφθ]
    · obtain ⟨i, rfl⟩ := (hre k).2 hk
      have := hP (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X'] at this
      exact this
  have hinv : ∀ a : ℂ_[p], σ • σ⁻¹ • a = a := fun a => by
    have e1 : (σ * σ⁻¹) • a = σ • σ⁻¹ • a := mul_smul σ σ⁻¹ a
    rw [← e1, mul_inv_cancel]
    exact one_smul (padicAbsGaloisGroup p) a
  refine ⟨φ, hφ, hc, hθ, fun h3 => surjective_of_isometry_of_mem_range G G' φ hφ (fun a => ⟨G.io (σ⁻¹ • a), by
    rw [hio, hinv]⟩) fun l => ⟨∑ k, G.θ k * G.io (σ⁻¹ • N' k l), ?_⟩⟩
  have e1 : ∀ x, φ (G.θ x * G.io (σ⁻¹ • N' x l)) = ∑ m, G'.θ m * G'.io (N m x * N' x l) := by
    intro x
    rw [map_mul, hθ, hio, hinv, Finset.sum_mul]
    simp only [mul_assoc, map_mul]
  rw [map_sum, Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
  have e2 : ∀ m, ∑ x, G'.θ m * G'.io (N m x * N' x l) = G'.θ m * G'.io ((N * N') m l) := by
    intro m; rw [← Finset.mul_sum, ← map_sum, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun m _ => e2 m, h3, Finset.sum_eq_single l]
  · simp
  · intro m _ hm; simp [Matrix.one_apply_ne hm]
  · simp

theorem gh_emb : EmbeddingStatement p := fun g g' G G' σ N N' hN hN' h =>
  ⟨exists_isometric_embedding_linear g g' G G' σ N N' hN hN' h, exists_isometric_extension_linear_in_theta g g' G G' σ N N' hN hN' h⟩

end AbsoluteGrothendieck.W71.GaussFamilies
