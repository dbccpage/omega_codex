import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.CompositeValuation
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros

noncomputable section

namespace PadicSections
namespace G

open B

theorem lift_mem_compositeValuationSubring_iff {K0 K1 : Type} [Field K0] [Field K1] [Algebra K0 K1] (w : ValuationSubring K1)
    (V : ValuationSubring (IsLocalRing.ResidueField w)) (σ1 : K1 ≃ₐ[K0] K1)
    (τ : IsLocalRing.ResidueField w → IsLocalRing.ResidueField w) (hk : ∀ y, σ1 y ∈ w ↔ y ∈ w)
    (hr : ∀ (a : K1) (ha : a ∈ w) (hs : σ1 a ∈ w),
      IsLocalRing.residue w ⟨σ1 a, hs⟩ = τ (IsLocalRing.residue w ⟨a, ha⟩))
    (hτ : ∀ a, τ a ∈ V ↔ a ∈ V) (y : K1) :
    σ1 y ∈ compositeValuationSubring w V ↔ y ∈ compositeValuationSubring w V := by
  rw [compositeValuationSubring_mem, compositeValuationSubring_mem]
  constructor
  · rintro ⟨h1, h2⟩
    have hy1 := (hk y).1 h1
    rw [hr y hy1 h1] at h2
    exact ⟨hy1, (hτ _).1 h2⟩
  · rintro ⟨h1, h2⟩
    have hy1 := (hk y).2 h1
    refine ⟨hy1, ?_⟩
    rw [hr y h1 hy1]
    exact (hτ _).2 h2

theorem compositeValuationSubring_valuation_lift_sub_lt_one {K0 K1 : Type} [Field K0] [Field K1] [Algebra K0 K1] (w : ValuationSubring K1)
    (V : ValuationSubring (IsLocalRing.ResidueField w)) (σ1 : K1 ≃ₐ[K0] K1)
    (τ : IsLocalRing.ResidueField w → IsLocalRing.ResidueField w) (hk : ∀ y, σ1 y ∈ w ↔ y ∈ w)
    (hr : ∀ (a : K1) (ha : a ∈ w) (hs : σ1 a ∈ w),
      IsLocalRing.residue w ⟨σ1 a, hs⟩ = τ (IsLocalRing.residue w ⟨a, ha⟩))
    (hsmall : ∀ r ∈ V, V.valuation (τ r - r) < 1) (y : K1) (hy : y ∈ compositeValuationSubring w V) :
    (compositeValuationSubring w V).valuation (σ1 y - y) < 1 := by
  obtain ⟨h1, h2⟩ := (compositeValuationSubring_mem w V y).1 hy
  have hs := (hk y).2 h1
  have hsub : σ1 y - y ∈ w := w.sub_mem hs h1
  refine compositeValuationSubring_lt w V _ hsub ?_
  have e : IsLocalRing.residue w ⟨σ1 y - y, hsub⟩ =
      IsLocalRing.residue w ⟨σ1 y, hs⟩ - IsLocalRing.residue w ⟨y, h1⟩ := by
    rw [← map_sub]; rfl
  rw [e, hr y h1 hs]
  exact hsmall _ h2

theorem place_valuation_sub_lt_one_of_fixes_constants {κ0 R0 R : Type} [Field κ0] [IsAlgClosed κ0] [Field R0] [Field R]
    [Algebra κ0 R] [Algebra R0 R] (hF : IsFunField κ0 R) (V : HPlace κ0 R) (σ : R ≃ₐ[R0] R)
    (hc : ∀ c : κ0, σ (algebraMap κ0 R c) = algebraMap κ0 R c) (hσ : ∀ a, σ a ∈ V.1 ↔ a ∈ V.1) :
    ∀ r ∈ V.1, V.1.valuation (σ r - r) < 1 := by
  intro r hr
  obtain ⟨c, hcV⟩ := PlaceZerosFinite.res_exists hF V hr
  have hm := valuation_algEquiv_lt_one_of_stable V.1 σ hσ _ hcV
  have e : σ r - r = σ (r - algebraMap κ0 R c) - (r - algebraMap κ0 R c) := by
    rw [map_sub, hc]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm hcV)

end G
end PadicSections
