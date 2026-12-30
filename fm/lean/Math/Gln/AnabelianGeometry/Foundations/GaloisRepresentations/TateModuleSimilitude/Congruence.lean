import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleSimilitude.MatrixOfAutomorphism
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleSimilitude.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingProduct

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace MulVecCongruence

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {l : ℕ} [hl : Fact l.Prime]
  {ζ : ℕ → Ω} {n : Type} [Fintype n]

theorem coe_mulVec (gZ : Matrix n n ℤ_[l]) (x : n → ℤ_[l]) :
    (fun i => ((gZ *ᵥ x) i : ℚ_[l])) = (gZ.map ((↑) : ℤ_[l] → ℚ_[l])) *ᵥ fun i => (x i : ℚ_[l]) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, PadicInt.coe_sum, PadicInt.coe_mul]
  rfl

theorem cong (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (Ψ : Matrix n n ℤ_[l]) (hTl : IsTorsionBasisWithWeilPairing l T ζ ι Ψ) (hζ : IsCompatibleRootsOfUnity₄ l ζ)
    (σ : Ω ≃ₐ[K] Ω) (gZ : Matrix n n ℤ_[l]) (hg : GlS ι σ (gZ.map ((↑) : ℤ_[l] → ℚ_[l])))
    (hsig : ∀ j A B, A ∈ T.TorsionPreimageSubgroup (l ^ j) → B ∈ T.TorsionPreimageSubgroup (l ^ j) → σ (T.ee (l ^ j) A B) = T.ee (l ^ j) (σ • A) (σ • B))
    (χ : ℤ_[l]) (hχ : ∀ j, ∃ c : ℕ, σ (ζ j) = ζ j ^ c ∧ χ - (c : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j})
    (j : ℕ) (x y : n → ℤ_[l]) :
    (gZ *ᵥ x) ⬝ᵥ Ψ *ᵥ (gZ *ᵥ y) - χ * (x ⬝ᵥ Ψ *ᵥ y) ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
  obtain ⟨hk, -, -, -, hf⟩ := hTl
  obtain ⟨c, hc, hcχ⟩ := hχ j
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (x i : ℚ_[l])))
  obtain ⟨B, hB⟩ := QuotientAddGroup.mk_surjective (ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => (y i : ℚ_[l])))
  have hAm : A ∈ T.TorsionPreimageSubgroup (l ^ j) := PadicSections.G.WeilPairingProduct.tors ι hk j x A hA.symm
  have hBm : B ∈ T.TorsionPreimageSubgroup (l ^ j) := PadicSections.G.WeilPairingProduct.tors ι hk j y B hB.symm
  have hσA : ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => ((gZ *ᵥ x) i : ℚ_[l])) = cl T (σ • A) := by
    rw [coe_mulVec, ← Matrix.mulVec_smul]
    exact hg _ A hA.symm
  have hσB : ι (((l : ℚ_[l]) ^ j)⁻¹ • fun i => ((gZ *ᵥ y) i : ℚ_[l])) = cl T (σ • B) := by
    rw [coe_mulVec, ← Matrix.mulVec_smul]
    exact hg _ B hB.symm
  have e1 := hf j x y A B hA.symm hB.symm
  have e2 := hf j _ _ _ _ hσA hσB
  have e3 := hsig j A B hAm hBm
  rw [e1, e2, map_pow, hc, ← pow_mul] at e3
  have hd := PadicSections.G.PairingDiscreteLogarithmMatrix.zeta_inj hζ j _ _ e3
  have hd' := PadicSections.G.PadicSpanTelescoping.int_mem_span _ j hd
  push_cast at hd'
  have s1 := PadicInt.appr_spec j ((gZ *ᵥ x) ⬝ᵥ Ψ *ᵥ (gZ *ᵥ y))
  have s2 := PadicInt.appr_spec j (x ⬝ᵥ Ψ *ᵥ y)
  set q2 := (gZ *ᵥ x) ⬝ᵥ Ψ *ᵥ (gZ *ᵥ y)
  set q1 := x ⬝ᵥ Ψ *ᵥ y
  have e : q2 - χ * q1 = (q2 - (q2.appr j : ℤ_[l])) +
      (((q2.appr j : ℕ) : ℤ_[l]) - (c : ℤ_[l]) * (q1.appr j : ℤ_[l])) +
      (c : ℤ_[l]) * ((q1.appr j : ℤ_[l]) - q1) - (χ - (c : ℤ_[l])) * q1 := by ring
  rw [e]
  refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ s1 hd') ?_) (Ideal.mul_mem_right _ _ hcχ)
  refine Ideal.mul_mem_left _ _ ?_
  rw [← neg_sub]
  exact (Ideal.neg_mem_iff _).2 s2

end MulVecCongruence
end G
end PadicSections
