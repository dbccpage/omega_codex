import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.NoMonodromy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.SphericalReplacement
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Basic
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open Matrix
open LocalCorrespondence (lf WD)

section
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem pow_eig (U : WD x n) (g : x.W) {μ : ℂ} {b : Fin n → ℂ} (he : U.ρ g *ᵥ b = μ • b) (k : ℕ) :
    U.ρ (g ^ k) *ᵥ b = μ ^ k • b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm μ]

theorem eig_le_one (U : WD x n) (hU : ∃ C : ℝ, ∀ w i j, ‖U.ρ w i j‖ ≤ C) {g : x.W} {μ : ℂ}
    {b : Fin n → ℂ} (hb : b ≠ 0) (he : U.ρ g *ᵥ b = μ • b) : ‖μ‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hU
  obtain ⟨l, hl⟩ : ∃ l, b l ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  set D : ℝ := ∑ m, C * ‖b m‖ with hD
  have hk : ∀ k : ℕ, ‖μ‖ ^ k * ‖b l‖ ≤ D := by
    intro k
    have e := congrFun (pow_eig U g he k) l
    have e2 : ‖μ‖ ^ k * ‖b l‖ = ‖(U.ρ (g ^ k) *ᵥ b) l‖ := by
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    rw [e2, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _ _) (norm_nonneg _)
  by_contra hμ
  push Not at hμ
  have hbl : 0 < ‖b l‖ := norm_pos_iff.2 hl
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (D / ‖b l‖) hμ
  rw [div_lt_iff₀ hbl] at hk'
  exact absurd (hk k) (not_le.2 hk')

theorem eig_norm_one (U : WD x n) (hU : ∃ C : ℝ, ∀ w i j, ‖U.ρ w i j‖ ≤ C) {g : x.W} {μ : ℂ}
    {b : Fin n → ℂ} (hb : b ≠ 0) (he : U.ρ g *ᵥ b = μ • b) : ‖μ‖ = 1 := by
  have h1 := eig_le_one U hU hb he
  have hinv : U.ρ g⁻¹ *ᵥ (U.ρ g *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [he, zero_smul, Matrix.mulVec_zero] at hinv
    exact hb hinv.symm
  have he' : U.ρ g⁻¹ *ᵥ b = μ⁻¹ • b := by
    rw [he, Matrix.mulVec_smul] at hinv
    calc U.ρ g⁻¹ *ᵥ b = μ⁻¹ • (μ • U.ρ g⁻¹ *ᵥ b) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      _ = μ⁻¹ • b := by rw [hinv]
  have h2 := eig_le_one U hU hb he'
  rw [norm_inv] at h2
  have hpos : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
  have : 1 ≤ ‖μ‖ := by
    by_contra h
    push Not at h
    have := one_lt_inv_iff₀.2 ⟨hpos, h⟩
    linarith
  linarith

theorem summand_bdd {k : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {s : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) (hs : ∀ i, s i = 0) (hU : ArtinGalois.RamifiedPlaceBounds.Bdd U) (i : Fin k) (Φ : x.W) :
    (V i).N = 0 ∧ ∀ (μ : ℂ) (a : Fin (d i) → ℂ), a ≠ 0 → (V i).ρ Φ *ᵥ a = μ • a → ‖μ‖ = 1 := by
  obtain ⟨hn, j, hj, hjw⟩ := h
  have hinj := ArtinGaloisProofs.BaseChangeExactness.summand_inj hn j hj i
  refine ⟨?_, fun μ a ha he => ?_⟩
  · have e := (hjw i).1
    rw [hU.1, Matrix.zero_mul] at e
    ext p q
    have h1 := hinj ((V i).N *ᵥ Pi.single q 1) (by
      rw [Matrix.mulVec_mulVec, ← e, Matrix.zero_mulVec])
    have h2 := congrFun h1 p
    simpa [Matrix.mulVec_single_one] using h2
  · have hb : j i *ᵥ a ≠ 0 := fun h0 => ha (hinj a h0)
    have e : U.ρ Φ *ᵥ (j i *ᵥ a) = μ • (j i *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, (hjw i).2 Φ, hs i]
      simp [LocalCorrespondence.LF.nrm, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]
    exact eig_norm_one U hU.2 hb e

end
end ArtinGaloisProofs.entLocA
