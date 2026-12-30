import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PowerCongruence
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.SameValuationRing

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open NumberField

theorem residue_eq_iff_valuation_sub_lt_one₄ (u : ValuationSubring (HE.Cl ℚ)) (x y : u) :
    IsLocalRing.residue u x = IsLocalRing.residue u y ↔ u.valuation ((x : HE.Cl ℚ) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem exists_frobenius_mem_at_place (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (hW : IsOpen (W : Set (HE.GK ℚ)))
    (u : ValuationSubring (HE.Cl ℚ)) (hu : u ≠ ⊤) : ∃ g ∈ W, IsFrobeniusAtValuationSubring W g u := by
  have := pu_isMaximal W u hu
  obtain ⟨p, n, -, -, hp, H⟩ := Ideal.exists_prime_and_absNorm_eq_pow (pu W u)
  have : Fact p.Prime := ⟨hp⟩
  have hmem : ((p : ℕ) : 𝓞 (Fx W)) ∈ pu W u := by
    refine (pu_isPrime W u).mem_of_pow_mem n ?_
    have h0 := Ideal.absNorm_mem (pu W u)
    rw [H] at h0
    exact_mod_cast h0
  have hv : u.valuation ((p : ℕ) : HE.Cl ℚ) < 1 := by
    have := (mem_pu_iff_valuation_lt_one W u _).mp hmem
    simpa using this
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField u) = 0 := by
    have e : ((p : ℕ) : IsLocalRing.ResidueField u) = IsLocalRing.residue u ((p : ℕ) : u) := by simp
    rw [e, ← map_zero (IsLocalRing.residue u), residue_eq_iff_valuation_sub_lt_one₄]
    simpa using hv
  have : CharP (IsLocalRing.ResidueField u) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  let π₂ : u →+* IsLocalRing.ResidueField u := IsLocalRing.residue u
  let π₁ : u →+* IsLocalRing.ResidueField u := (iterateFrobenius (IsLocalRing.ResidueField u) p n).comp π₂
  have hπ₁ : ∀ x, π₁ x = π₂ (x ^ (p ^ n)) := fun x => by
    rw [map_pow]; rfl
  have : IsLocalHom π₁ := by
    refine ⟨fun x hx => ?_⟩
    rw [hπ₁] at hx
    exact (isUnit_pow_iff (pow_ne_zero _ hp.ne_zero)).mp (isUnit_of_map_unit π₂ _ hx)
  have := isGalois_rat_closure
  have : IsGalois (Fx W) (HE.Cl ℚ) := IsGalois.tower_top_of_isGalois ℚ (Fx W) (HE.Cl ℚ)
  obtain ⟨g, hgu, hg⟩ := HR.exists_algEquiv_stabilizer_conj_residue_maps (Fx W) (HE.Cl ℚ) (IsLocalRing.ResidueField u) u π₁ π₂ (by
    intro a ha haA
    obtain ⟨y, hy⟩ := (Subring.mem_inf.mp haA).2
    rw [hπ₁]
    show IsLocalRing.residue u _ = IsLocalRing.residue u _
    rw [residue_eq_iff_valuation_sub_lt_one₄]
    have := valuation_pow_absNorm_sub_lt_one W u hu y (by rw [show ((y : HE.Cl ℚ)) = a from hy]; exact ha)
    rw [H] at this
    simpa [← hy] using this)
  refine ⟨g.restrictScalars ℚ, ?_, hu, fun a => (hgu a).symm, fun a ha => ?_⟩
  · have hm : g.restrictScalars ℚ ∈ (Fx W).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact g.commutes ⟨x, hx⟩
    exact (SetLike.ext_iff.mp (fixingSubgroup_Fx_of_isOpen W hW) _).mp hm
  · have h1 := hg a ha ((hgu a).mp ha)
    rw [hπ₁] at h1
    have h2 := (residue_eq_iff_valuation_sub_lt_one₄ u _ _).mp h1
    rw [H]
    change u.valuation (g a - a ^ p ^ n) < 1
    simpa using h2


end RealQuadraticModularity
end G
end PadicSections
