import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.NormalizedEigenvalues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SphericalFixedVector
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem norm_normalisedValue_of_not_mem (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (W₀ : Finset (Pl k)) (b : Pl k × ℕ)
    (hb : b.1 ∉ W₀) (hp : (p : 𝓞 k) ∉ b.1.asIdeal) (s₁ s₂ : Multiset ℂ) :
    ‖nvD (n := n) p ι κ W₀ b (UnitaryTraceFormula.ev b.1 (2 * n + 1) b.2 s₁) - nvD (n := n) p ι κ W₀ b (UnitaryTraceFormula.ev b.1 (2 * n + 1) b.2 s₂)‖ =
      ‖ι.symm (s₁.esymm b.2 - s₂.esymm b.2)‖ := by
  obtain ⟨m, hm⟩ := ArtinGaloisProofs.B3spec.even_iN (i := b.2) (N := 2 * n + 1) ⟨n, rfl⟩
  unfold nvD
  rw [if_neg hb, if_neg hb, ArtinGaloisProofs.B3spec.ev_eq _ _ _ _ m hm, ArtinGaloisProofs.B3spec.ev_eq _ _ _ _ m hm, ← map_sub, ← mul_sub, map_mul,
    map_pow, map_natCast, norm_mul, norm_pow, ArtinGaloisProofs.B3spec.norm_absNorm _ p hp, one_pow, one_mul]

theorem normalisedValue_of_mem (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ f : ℕ) (W₀ : Finset (Pl k)) (b : Pl k × ℕ)
    (hb : b.1 ∈ W₀) (hq : (SymplecticTransfer.qv b.1 : ℝ) = (p : ℝ) ^ f) (hκ : 0 < κ) (s₁ s₂ : Multiset ℂ) :
    nvD (n := n) p ι κ W₀ b (UnitaryTraceFormula.ev b.1 (2 * n + 1) b.2 s₁) - nvD (n := n) p ι κ W₀ b (UnitaryTraceFormula.ev b.1 (2 * n + 1) b.2 s₂) =
      (p : AutomorphyLiftingStatement.Ql p) ^ (f * (κ * b.2 * (2 * n + 1 - b.2) / 2)) * ι.symm (s₁.esymm b.2 - s₂.esymm b.2) := by
  obtain ⟨m, hm⟩ := ArtinGaloisProofs.B3spec.even_iN (i := b.2) (N := 2 * n + 1) ⟨n, rfl⟩
  have hA : Ideal.absNorm b.1.asIdeal = p ^ f := by
    unfold SymplecticTransfer.qv at hq; exact_mod_cast hq
  have e1 : (κ - 1) * b.2 * (2 * n + 1 - b.2) / 2 = (κ - 1) * m := by
    rw [mul_assoc, hm, show (κ - 1) * (m + m) = 2 * ((κ - 1) * m) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  have e2 : κ * b.2 * (2 * n + 1 - b.2) / 2 = κ * m := by
    rw [mul_assoc, hm, show κ * (m + m) = 2 * (κ * m) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  have e3 : f * ((κ - 1) * m) + f * m = f * (κ * m) := by
    obtain ⟨j, rfl⟩ : ∃ j, κ = j + 1 := ⟨κ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  unfold nvD
  rw [if_pos hb, if_pos hb, ArtinGaloisProofs.B3spec.ev_eq _ _ _ _ m hm, ArtinGaloisProofs.B3spec.ev_eq _ _ _ _ m hm, hA, ← mul_sub, ← map_sub,
    ← mul_sub, map_mul, map_pow, map_natCast, ← mul_assoc, e1, e2, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add, e3]

def Good (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (W₀ : Finset (Pl k)) (w₁ : Pl k)
    (σ₀ σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) : Prop :=
  (∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → (p : 𝓞 k) ∉ w.asIdeal →
    ∀ j, ‖ι.symm ((AutomorphicTensorProduct.sat (σ w)).esymm j - (AutomorphicTensorProduct.sat (σ₀ w)).esymm j)‖ < 1) ∧
  ∀ w ∈ W₀, ∀ f : ℕ, (SymplecticTransfer.qv w : ℝ) = (p : ℝ) ^ f → ∀ j ≤ 2 * n + 1,
    ‖(p : AutomorphyLiftingStatement.Ql p) ^ (f * (κ * j * (2 * n + 1 - j) / 2)) *
      ι.symm (((AutomorphicTensorProduct.sat (σ w)).map (·⁻¹)).esymm j - ((AutomorphicTensorProduct.sat (σ₀ w)).map (·⁻¹)).esymm j)‖ < 1

theorem exists_witness_of_not_good (p : ℕ) [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (κ : ℕ) (W₀ : Finset (Pl k)) (w₁ : Pl k)
    (σ₀ σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w)) (hκ : 0 < κ) (hsp : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w)
    (hW : ∀ w ∈ W₀, (p : 𝓞 k) ∈ w.asIdeal) (h1 : w₁ ∉ W₀) (h1c : cP w₁ ∉ W₀)
    (hcard : ∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ →
      Multiset.card (AutomorphicTensorProduct.sat (σ w)) = 2 * n + 1 ∧ Multiset.card (AutomorphicTensorProduct.sat (σ₀ w)) = 2 * n + 1)
    (hbad : ¬ Good p ι κ W₀ w₁ σ₀ σ) :
    ∃ b : Pl k × ℕ, OkD (n := n) p W₀ w₁ b ∧
      ¬ ‖nvD (n := n) p ι κ W₀ b (baseHeckeEigenvalue W₀ σ b) - nvD (n := n) p ι κ W₀ b (baseHeckeEigenvalue W₀ σ₀ b)‖ < 1 := by
  unfold Good at hbad
  rw [not_and_or] at hbad
  rcases hbad with h | h
  · simp only [not_forall] at h
    obtain ⟨w, hs, e1, e2, hp, j, hj⟩ := h
    have hw0 : w ∉ W₀ := fun e => hp (hW w e)
    by_cases hjN : j ≤ 2 * n + 1
    · refine ⟨(w, j), ⟨hs, e1, e2, hjN, Or.inl hp⟩, ?_⟩
      unfold baseHeckeEigenvalue
      rw [if_neg hw0, if_neg hw0, norm_normalisedValue_of_not_mem p ι κ W₀ (w, j) hw0 hp]
      exact hj
    · exfalso
      apply hj
      rw [ArtinGaloisProofs.B3spec.esymm_big _ _ j (hcard w hs e1 e2).1 (by omega),
        ArtinGaloisProofs.B3spec.esymm_big _ _ j (hcard w hs e1 e2).2 (by omega), sub_zero, map_zero, norm_zero]
      exact one_pos
  · simp only [not_forall] at h
    obtain ⟨w, hw, f, hq, j, hjN, hj⟩ := h
    refine ⟨(w, j), ⟨hsp w (hW w hw), fun e => h1 (e ▸ hw), fun e => h1c (e ▸ hw), hjN, Or.inr hw⟩, ?_⟩
    unfold baseHeckeEigenvalue
    rw [if_pos hw, if_pos hw, normalisedValue_of_mem p ι κ f W₀ (w, j) hw hq hκ]
    exact hj

end ArtinAllFieldsProofs.SphericalFixedVector
