import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.ConjugacyExtendsAllPrimes
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.Part01
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.GoodPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.FrobeniusOnCuspsAllPrimes
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.GeometricGroupAllPrimes
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

open NrLE

theorem eq_one_of_mem_ker_of_commute_section (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)) (hS : S.Finite)
    (hOL : Fin0.ContainsPlacesOverPrime 2 S) (W : Subgroup (HE.GK K)) (hW : IsOpen (W : Set (HE.GK K)))
    (s : W →* Fin0.TripodPairGroup K 2) (hπ : ∀ g, Fin0.Tpi K 2 (s g) = g) (z : Fin0.TripodPairGroup K 2)
    (hz : z ∈ (Fin0.Tpi K 2).ker) (hc : ∀ g, z * s g = s g * z) : z = 1 := by
  obtain ⟨_, hKc, hKt, hSepTf, -, hcj⟩ := tripod_geometric_group_all_primes 2 Nat.prime_two K
  obtain ⟨hSep, hTf⟩ := @hSepTf inferInstance
  obtain ⟨I, -, -, hFr⟩ := hermite_frobenius_open_subgroup K S hS W hW
  have htop : IsOpen ((⊤ : Subgroup W) : Set W) := by rw [Subgroup.coe_top]; exact isOpen_univ
  obtain ⟨σ, -, ⟨p, u, hp, hu, hb, hF⟩, -⟩ := hFr ⊤ ⊤ inferInstance htop le_rfl 1 (Subgroup.mem_top _)
  have hl0 : ((2 : ℕ) : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0 := fun h => hb (hOL u hu h)
  obtain ⟨hp2, -, -⟩ := good_of_degree_one_frobenius K 2 p Nat.prime_two hp u σ hu hF hl0
  obtain ⟨x, hx, hxq⟩ := fin0SqA_holds 2 Nat.prime_two K
  let al : W →* MulAut (Fin0.Tpi K 2).ker := Fin0.AdS s
  have hal : ∀ g (y : (Fin0.Tpi K 2).ker), ((al g y : (Fin0.Tpi K 2).ker) : Fin0.TripodPairGroup K 2) =
      s g * y * (s g)⁻¹ := fun g y => MulAut.conjNormal_apply _ _
  have halc : ∀ g, Continuous (al g) := fun g => continuous_conjNormal_tripodKer hcj (s g)
  have hSc : Fin0.FgSc x al σ p := by
    refine ⟨hp.two_le, fun i => ?_⟩
    have hFrs : HE.Fr p (Fin0.Tpi K 2 (s σ)) u 1 := by rw [hπ]; exact hF
    obtain ⟨g, hg, hge⟩ := hxq p hp hp2 u hu hl0 (s σ) hFrs i
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    rw [hal, hge]
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv]
  have key := (deviation_filtration_rigid (Fin0.Tpi K 2).ker (Fin 2) x hx hTf W al halc σ p hSc).2 hSep ⟨z, hz⟩
    (Subtype.ext (by show s σ * z * (s σ)⁻¹ = z; rw [← hc σ, mul_inv_cancel_right]))
  exact congrArg Subtype.val key

end ModTwoSections
end G
end PadicSections
