import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MaximalIsotropicSubspaces.Defs
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section

open Classical Matrix

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem Mi_torsionLevelSubgroup {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n] {ζ : ℕ → Ω}
    {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {Ψ : Matrix n n ℤ_[l]} (hTl : IsTorsionBasisWithWeilPairing l T ζ ι Ψ) (hζ : IsCompatibleRootsOfUnity₄ l ζ)
    (W : Submodule ℚ_[l] (n → ℚ_[l])) (hW : ∀ y, y ∈ W ↔ ∀ x ∈ W, x ⬝ᵥ Ψq Ψ *ᵥ y = 0)
    (hG : ∀ g, IsAutomorphismMatrix ι g → W.map g.mulVecLin ≤ W)
    (hσ : ∀ σ : Ω ≃ₐ[K] Ω, ∃ g : Matrix n n ℚ_[l], GlS ι σ g) (m : ℕ) :
    IsStableMaximalIsotropic T (l ^ (2 * m)) (torsionLevelSubgroup ι W m) := by
  set j := 2 * m
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine ⟨fun A => ⟨fun hA => ⟨hA.1, ?_⟩, fun ⟨hA, hee⟩ => ?_⟩, ?_⟩
  · rintro B ⟨hB, y, hy, hyB⟩
    obtain ⟨x, hx, hxA⟩ := hA.2
    rw [pairing_eq_one_iff_norm_le_one hTl hζ j hA.1 hB hxA hyB, (hW y).1 hy x hx, mul_zero, norm_zero]
    exact zero_le_one
  · have htor : cl T A ∈ ι.range := by
      rw [hTl.2.1]
      exact ⟨j, by rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact hA⟩
    obtain ⟨x₀, hx₀⟩ := htor
    have hdual : ∀ w ∈ W, (∀ i, ‖w i‖ ≤ 1) → ‖x₀ ⬝ᵥ Ψq Ψ *ᵥ w‖ ≤ 1 := by
      intro w hw hwi
      set y := ((l : ℚ_[l]) ^ j)⁻¹ • w
      obtain ⟨B, hB⟩ := QuotientAddGroup.mk_surjective (ι y)
      have hly : (l : ℚ_[l]) ^ j • y = w := by
        simp only [y, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hl0), one_smul]
      have hBT : B ∈ T.TorsionPreimageSubgroup (l ^ j) := by
        change (l ^ j) • B ∈ T.Λ
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
        change (l ^ j) • cl T B = 0
        rw [show cl T B = ι y from hB, ← map_prime_pow_smul_thetaQuotient, hly, hTl.1]
        exact hwi
      have hBW : B ∈ torsionLevelSubgroup ι W m := ⟨hBT, y, W.smul_mem _ hw, hB.symm⟩
      have := (pairing_eq_one_iff_norm_le_one hTl hζ j hA hBT hx₀ hB.symm).1 (hee B hBW)
      rwa [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, hly] at this
    obtain ⟨w₀, hw₀, hint⟩ := exists_mem_norm_sub_le_one_of_dual_integral Ψ hTl.2.2.1 hTl.2.2.2.1 W hW x₀ hdual
    refine ⟨hA, w₀, hw₀, ?_⟩
    have h0 : ι (x₀ - w₀) = 0 := (hTl.1 _).2 hint
    rw [map_sub, sub_eq_zero] at h0
    rw [← h0, hx₀]
  · rintro σ A ⟨hA, x, hx, hxA⟩
    obtain ⟨g, hg⟩ := hσ σ
    have hgx : ι (g *ᵥ x) = cl T (σ • A) := hg x A hxA
    have hxi := norm_pow_smul_le_one_of_mem_torsion ι hTl.1 j hA hxA
    have h0 : ι ((l : ℚ_[l]) ^ j • x) = cl T 0 := by rw [(hTl.1 _).2 hxi]; rfl
    have h1 := hg _ 0 h0
    rw [smul_zero, Matrix.mulVec_smul] at h1
    refine ⟨?_, g *ᵥ x, hG g ⟨σ, hg⟩ (Submodule.mem_map_of_mem hx), hgx⟩
    change (l ^ j) • (σ • A) ∈ T.Λ
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    change (l ^ j) • cl T (σ • A) = 0
    rw [← hgx, ← map_prime_pow_smul_thetaQuotient, h1]
    rfl

end PadicSections.G.ZarhinThetaJacobians
