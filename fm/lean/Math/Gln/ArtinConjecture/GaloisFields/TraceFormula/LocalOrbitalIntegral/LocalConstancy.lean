import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalOrbitalIntegral.CoordinateBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem norm_TF_ix_le {K : Type} [NormedField K] [IsUltrametricDist K] (n r : ℕ) (hr : 2 * r < n)
    (p : Matrix (Fin r) (Fin r) K) (hp : ∀ i j, ‖p i j‖ ≤ 1) (B : QL.OffBlockIndex n r → K) (β : ℝ) (hβ : 0 ≤ β)
    (hB : ∀ c, ‖B (ix n r hr c)‖ ≤ β) (c : Fin r) : ‖ConjugatedCoordinates n r p B (ix n r hr c)‖ ≤ β := by
  unfold ConjugatedCoordinates
  rw [dif_pos ⟨by simp [ix], hr⟩]
  refine ultrametric_norm_sum_le₅ _ _ β hβ fun d _ => ?_
  rw [norm_mul]
  have e : ‖B ⟨(⟨d.val, by omega⟩, (ix n r hr c).1.2), by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ix, Fin.lt_def] <;> omega⟩‖ = ‖B (ix n r hr d)‖ := by
    rw [apply_eq_of_index_val_eq n r B _ (ix n r hr d) (by simp [ix]) (by simp [ix])]
  calc ‖p ⟨(ix n r hr c).1.1.val, _⟩ d‖ * _ ≤ 1 * β := by
        refine mul_le_mul (hp _ _) ?_ (norm_nonneg _) zero_le_one
        rw [e]; exact hB d
    _ = β := one_mul β

theorem norm_dlt_le {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (hr1 : 1 ≤ r)
    (p : Matrix (Fin r) (Fin r) Q.x.K) (ε : ℝ) (hε : 0 ≤ ε) (hp : p ∈ IdentityEntrywiseBall r ε) (bF : QL.OffBlockIndex n r → Q.x.K) (β : ℝ)
    (hβ : 0 ≤ β) (hb : ∀ c, ‖bF (ix n r hr c)‖ ≤ β) : ‖dlt Q n r hr hr1 p bF‖ ≤ ε * β := by
  unfold dlt
  refine ultrametric_norm_sum_le₅ _ _ _ (mul_nonneg hε hβ) fun c _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hp _ _) (hb c) (norm_nonneg _) hε

theorem loc_const {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (hr1 : 1 ≤ r) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hT : Q.Test ω Φ) (a₁ a₂ : Q.x.G r) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < 1 ∧ ∀ p₁ p₂ : Q.x.G r, p₁.val ∈ IdentityEntrywiseBall r ε' → p₂.val ∈ IdentityEntrywiseBall r ε' →
      Q.SplitSliceIntegral n r Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral n r Φ a₁ a₂ := by
  obtain ⟨ε, hε, hε1, hΦ⟩ := phi_inv Q n r (by omega) ω Φ hT
  obtain ⟨ρ, hρ, hψ⟩ := psi_ball Q.x Q.D
  obtain ⟨β, hβ0, hβ⟩ := beta_bound Q n r hr hr1 ω Φ hT a₁ a₂
  have hβ1 : 0 < β + 1 := by linarith
  refine ⟨min ε (ρ / (β + 1)), lt_min hε (div_pos hρ hβ1), lt_of_le_of_lt (min_le_left _ _) hε1,
    fun p₁ p₂ h₁ h₂ => ?_⟩
  set ε' := min ε (ρ / (β + 1)) with hε'
  have hε'0 : 0 ≤ ε' := le_of_lt (lt_min hε (div_pos hρ hβ1))
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_left _ _) hε1
  have mono : ∀ p : Matrix (Fin r) (Fin r) Q.x.K, p ∈ IdentityEntrywiseBall r ε' → p ∈ IdentityEntrywiseBall r ε :=
    fun p hp i j => (hp i j).trans (min_le_left _ _)
  obtain ⟨i₁, i₁'⟩ := norm_apply_and_inv_le_one_of_mem_Vb Q r ε' hε'0 hε'1 p₁ h₁
  obtain ⟨i₂, i₂'⟩ := norm_apply_and_inv_le_one_of_mem_Vb Q r ε' hε'0 hε'1 p₂ h₂
  have hsmall : ε' * β ≤ ρ := by
    calc ε' * β ≤ ρ / (β + 1) * β := mul_le_mul_of_nonneg_right (min_le_right _ _) hβ0
      _ ≤ ρ / (β + 1) * (β + 1) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hρ.le hβ1.le)
      _ = ρ := div_mul_cancel₀ ρ hβ1.ne'
  refine HH_mul_right_eq_of_character_dlt_eq_one Q n r hr hr1 Φ a₁ a₂ p₁ p₂ i₁ i₁' i₂ i₂' (hΦ p₁ p₂ (mono _ h₁) (mono _ h₂)) ?_
  intro bM bF bF' hne
  have hB := hβ bM _ _ hne
  have back : ∀ (p : Q.x.G r) (b : QL.OffBlockIndex n r → Q.x.K), b = ConjugatedCoordinates n r (p⁻¹).val (ConjugatedCoordinates n r p.val b) := by
    intro p b; rw [TF_TF_eq_TF_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, TF_one_apply]
  have b1 : ∀ c, ‖bF (ix n r hr c)‖ ≤ β := by
    intro c; rw [back p₁ bF]; exact norm_TF_ix_le n r hr _ i₁' _ β hβ0 (fun d => (hB d).1) c
  have b2 : ∀ c, ‖bF' (ix n r hr c)‖ ≤ β := by
    intro c; rw [back p₂ bF']; exact norm_TF_ix_le n r hr _ i₂' _ β hβ0 (fun d => (hB d).2) c
  exact ⟨hψ _ ((norm_dlt_le Q n r hr hr1 _ ε' hε'0 h₁ bF β hβ0 b1).trans hsmall),
    hψ _ ((norm_dlt_le Q n r hr hr1 _ ε' hε'0 h₂ bF' β hβ0 b2).trans hsmall)⟩
end ArtinGaloisProofs.SplitLocalKernelBlocks
