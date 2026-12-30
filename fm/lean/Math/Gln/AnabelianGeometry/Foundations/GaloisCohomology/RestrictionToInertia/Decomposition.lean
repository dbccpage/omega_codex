import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.FiniteLevelConjugation
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def FrobeniusPowerFixesPlacesAbove : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (n : ℕ), 1 ≤ n → ∀ b : K, b ≠ 0 →
          ∀ (Om : Type) [Field Om] [Algebra K Om] (ep : Om → AlgebraicClosure kk) (y : Om)
            (ga : Om ≃ₐ[K] Om), CompatibleKummerGaloisData p kk K Om (Nat.card kk ^ n) b ep y ga →
          ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ w : ValuationSubring Om, w ≠ ⊤ → w.comap (algebraMap K Om) ∈ S →
            ∀ c ∈ IntermediateField.adjoin K (kO Om p ∪ {y}), (ga ^ N₁)⁻¹ c ∈ w ↔ c ∈ w

theorem resDec_of (hO : FrobeniusPowerFixesPlacesAbove) : DecompositionElementUniformPower := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSP n hn b hb Om _ _ ep y ga hG
  obtain ⟨N₁, hN₁, hw⟩ := hO p kk K hK S hSf hSP n hn b hb Om ep y ga hG
  refine ⟨N₁, hN₁, fun w hw0 hS => ?_⟩
  obtain ⟨hAC, hAlg, -⟩ := hG.1
  have : IsAlgClosed Om := hAC
  have : Algebra.IsAlgebraic K Om := hAlg
  set L1 : IntermediateField K Om := IntermediateField.adjoin K (kO Om p ∪ {y})
  have : Algebra.IsAlgebraic L1 Om := Algebra.IsAlgebraic.tower_top (K := K) L1
  obtain ⟨τ, hτ⟩ := exists_algEquiv_valuationSubring_of_comap_eq (F := L1) (resBas4_push (ga ^ N₁) w) w
    (fun a => (hw w hw0 hS a a.2))
  refine ⟨τ.restrictScalars K, ⟨τ.commutes ⟨y, IntermediateField.subset_adjoin K _ (Or.inr rfl)⟩,
    fun x hx => τ.commutes ⟨x, IntermediateField.subset_adjoin K _ (Or.inl hx)⟩⟩, fun a => ?_⟩
  rw [AlgEquiv.mul_apply]
  show τ ((ga ^ N₁) a) ∈ w ↔ a ∈ w
  rw [hτ, resBas4_mem, resBas_inv_mul]

end LFunctionModPrime
end G
end PadicSections
