import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.AlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.RankOneValuations
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G
namespace ClosureValuationRings

open B

theorem setCl_holds : GoodReductionAlmostAll.ClosureValuationRingsMeet := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK u hu
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hc : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hR := ClosureValuationRankOne.rankOne_holds p hp ka K hK u hu
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField u) = 0 := by
    have h1 : ((p : ℕ) : u) = 0 := by
      apply Subtype.ext
      push_cast
      exact CharP.cast_eq_zero (HE.Cl K) p
    rw [← map_natCast (IsLocalRing.residue u), h1, map_zero]
  have hrc : ringChar (IsLocalRing.ResidueField u) = p := CharP.ringChar_of_prime_eq_zero hp hp0
  have hcE : ringChar (HE.Cl K) = p := ringChar.eq (HE.Cl K) p
  refine ⟨⟨inferInstance, hu, GrdNineADropBasic_res_algClosed u, hR.2, by rw [hcE, hrc]⟩, ?_⟩
  have : CharP (IsLocalRing.ResidueField u) p := by
    rw [← hrc]; exact ringChar.charP _
  rw [Ne, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField u) p]
  intro hd
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd)

end ClosureValuationRings
end G
end PadicSections

end
