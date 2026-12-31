import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.Statements.GenusZeroDecomposition
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueFieldImage

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

theorem decomposition_fixes_finite_constants : DecompositionFixesFiniteFieldConstants := by
  intro p K _ u d hp _hu hdeg g hg x hx
  have hcard : Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap K (HE.Cl K)))) = p ^ d := hdeg
  have : Finite (IsLocalRing.ResidueField (u.comap (algebraMap K (HE.Cl K)))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hq2 : 2 ≤ p ^ d := by
    have := Finite.one_lt_card (α := IsLocalRing.ResidueField (u.comap (algebraMap K (HE.Cl K))))
    omega
  have hmem : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u := by
    intro a
    have h1 : g a ∈ HE.act g u ↔ g a ∈ u := by rw [hg]
    rw [← h1]
    unfold HE.act
    rw [ValuationSubring.mem_comap]
    simp
  have hx0 : (x : HE.Cl K) ^ (p ^ d) = x := by
    have := congrArg Subtype.val hx
    simpa using this
  have hxu : (x : HE.Cl K) ∈ u := mem_valuationSubring_of_pow_eq_self₂ u _ hq2 _ hx0
  let X : u := ⟨x, hxu⟩
  have hXq : X ^ (p ^ d) = X := Subtype.ext (by simpa [X] using hx0)
  let Y : u := ⟨g x, (hmem x).mpr hxu⟩
  have hYq : Y ^ (p ^ d) = Y := Subtype.ext (by
    show (g x) ^ (p ^ d) = g x
    rw [← map_pow, hx0])
  obtain ⟨k, hm⟩ := exists_congr_comap_of_pow_card_eq_self u (p ^ d) (by omega) hcard X hXq
  have hn := ValuationSubring.coe_mem_nonunits_iff.mpr hm
  rw [ValuationSubring.mem_nonunits_iff_or] at hn
  have hmY : Y - comapValuationInclusion₂ u k ∈ IsLocalRing.maximalIdeal u := by
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    have e1 : ((Y - comapValuationInclusion₂ u k : u) : HE.Cl K) = g ((X - comapValuationInclusion₂ u k : u) : HE.Cl K) := by
      show g x - algebraMap K (HE.Cl K) k = g ((x : HE.Cl K) - algebraMap K (HE.Cl K) k)
      rw [map_sub, AlgEquiv.commutes]
    rw [e1]
    rcases hn with h | h
    · left; rw [h, map_zero]
    · right
      rw [← map_inv₀, hmem]
      exact h
  have hrY : IsLocalRing.residue u Y = IsLocalRing.residue u X := by
    rw [← sub_eq_zero, ← map_sub]
    have : Y - X = (Y - comapValuationInclusion₂ u k) - (X - comapValuationInclusion₂ u k) := by ring
    rw [this, map_sub, (IsLocalRing.residue_eq_zero_iff _).mpr hmY,
      (IsLocalRing.residue_eq_zero_iff _).mpr hm, sub_self]
  have := eq_of_pow_eq_self_of_residue_eq u _ (residueField_natCast_card_eq_zero u _ hcard) Y X hYq hXq hrY
  exact congrArg Subtype.val this

end FamCut
end G
end PadicSections
