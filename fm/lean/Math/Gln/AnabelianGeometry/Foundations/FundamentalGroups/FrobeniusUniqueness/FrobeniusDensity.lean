import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusPlaces.Chebotarev
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.GaloisSubextension

noncomputable section

namespace PadicSections
namespace G

theorem exists_frobenius_mem_coset (p : ℕ) (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hK : B.IsFunField ka K) :
    ∀ (N : Subgroup (HE.GK K)), IsOpen (N : Set (HE.GK K)) → N.Normal → ∀ (g₀ : HE.GK K)
    (S' : Set (ValuationSubring K)), S'.Finite →
    ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S' ∧ ∃ (ph : HE.GK K) (d : ℕ),
      HE.DegIs p u d ∧ HE.Fr p ph u d ∧ g₀⁻¹ * ph ∈ N := by
  intro N hN _ g₀ S' hS'
  obtain ⟨T, hfd, hgal, hTN⟩ := exists_finite_isGalois_fixingSubgroup_le N hN
  have := hfd
  have := hgal
  obtain ⟨u, hu, hbu, ph, d, hdeg, hfr, hT, -⟩ := ChebotarevFrobeniusPlace.exists_place_frobenius_agreeing_of_chebotarev p hp hK T g₀ S' hS'
  refine ⟨u, hu, hbu, ph, d, hdeg, hfr, hTN ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  rw [AlgEquiv.mul_apply, hT y hy]
  exact g₀.symm_apply_apply y

theorem leaves_den (p : ℕ) (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (N : Subgroup (HE.GK K))
    (hN : IsOpen (N : Set (HE.GK K))) (hNn : N.Normal) (g₀ : HE.GK K)
    (S' : Set (ValuationSubring K)) (hS' : S'.Finite) :
    ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S' ∧ ∃ (ph : HE.GK K) (d : ℕ),
      HE.DegIs p u d ∧ HE.Fr p ph u d ∧ g₀⁻¹ * ph ∈ N :=
  exists_frobenius_mem_coset p hp hK N hN hNn g₀ S' hS'

end G
end PadicSections
