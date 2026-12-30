import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HomSums

noncomputable section

open Classical

namespace PadicSections.G.AnnihilatorStatement

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.ClassMapAdditivity

def AnG : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), PointsGenerateAfterReduction k T E z →
  ∀ S : AddSubgroup (ThetaQuotientGroup T), IsZeroSetOfSections k T (S : Set (ThetaQuotientGroup T)) → S ≠ ⊤ →
    ∃ (q : ℕ) (a : Fin q → ThetaQuotientGroup T →+ ThetaQuotientGroup T) (c : Fin q → ℤ_[l]), (∀ i, a i ∈ Hom k T T) ∧
      LinearIndependent ℤ a ∧ c ≠ 0 ∧ ∀ v, ι₀ v ∈ S → ∑ i, a i (ι₀ ((c i : ℚ_[l]) • v)) = 0

def AnH : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), PointsGenerateAfterReduction k T E z →
  ∀ S : AddSubgroup (ThetaQuotientGroup T), IsZeroSetOfSections k T (S : Set (ThetaQuotientGroup T)) →
  ∀ (q : ℕ) (a : Fin q → ThetaQuotientGroup T →+ ThetaQuotientGroup T) (c : Fin q → ℤ_[l]), (∀ i, a i ∈ Hom k T T) →
    LinearIndependent ℤ a → c ≠ 0 → (∀ v, ι₀ v ∈ S → ∑ i, a i (ι₀ ((c i : ℚ_[l]) • v)) = 0) →
    ∃ m : Fin q → ℤ, m ≠ 0 ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ S, x ∈ ι₀.range → (∑ i, m i • a i) (N • x) = 0

theorem an_of_anG_anH (hG : AnG) (hH : AnH) : AnnihilatorProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK l _ ζ n _ ι₀ Ψ hl hZt hTl r E z hGc S hSc hS
  obtain ⟨q, a, c, ha, hli, hc, hkill⟩ := hG p K k Ω hp hU h T hT hK l ζ n ι₀ Ψ hl hZt hTl r E z hGc S hSc hS
  obtain ⟨m, hm, N, hN, hmN⟩ := hH p K k Ω hp hU h T hT l ζ n ι₀ Ψ hl hZt hTl r E z hGc S hSc q a c ha hli hc hkill
  refine ⟨∑ i, ((N : ℤ) * m i) • a i, hom_sum hT _ a ha, ?_, ?_⟩
  · intro h0
    rw [Fintype.linearIndependent_iff] at hli
    apply hm
    funext i
    have := hli (fun i => (N : ℤ) * m i) h0 i
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (by exact_mod_cast h1) hN
    · exact h1
  · intro x hx hxT
    have e := hmN x hx hxT
    rw [map_nsmul] at e
    rw [AddMonoidHom.finsetSum_apply] at e ⊢
    rw [Finset.smul_sum] at e
    rw [← e]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_smul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply]
    exact natCast_zsmul _ _

end PadicSections.G.AnnihilatorStatement
