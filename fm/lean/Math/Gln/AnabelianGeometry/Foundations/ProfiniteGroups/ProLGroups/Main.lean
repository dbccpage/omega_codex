import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Datum
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Orbits
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Separation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.Transfer.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Index
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumTopology
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumProL
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Part01
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.UnitOrder
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Main

namespace PadicSections
namespace G

variable {l : ℕ}

theorem cgBlockA_free (D : SdDatum l) (hl : l.Prime) (hfr : freeRankFormulaByCharacters D) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ x : Fin d → D.E, (∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup D.E),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂) →
      CgFreeOn l x :=
  cgSd_free D hl hfr (freeOfSchreierCount_holds l)

theorem cgBlockA_G2 (D : SdDatum l) (hl : l.Prime) (hrk : characterLiftRankFormula D) : InfiniteOpenConjugates (DatumQuotientGroup D) :=
  cgSd_G2 D hl hrk (quotientTotallyDisconnected_holds l) cgSdProL_holds (characterCount_prime_pow_of_lifting l) cgOrb_holds cgSep_holds
    (cgStab_holds l) (transferRankLe_holds l) cgIdx_holds

theorem cgBlockA_G3 (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) (hl : l.Prime) (hrk : characterLiftRankFormula D)
    (heig : sdEigC D ph) (ga : DatumQuotientGroup D) (s : ℕ) (hs : 1 ≤ s) :
    ∀ g : DatumQuotientGroup D, ((ph.toMulEquiv ^ s).trans (MulAut.conj ga)) g = g → g = 1 :=
  datum_twisted_conj_fixed_eq_one D ph hl hrk heig (quotientTotallyDisconnected_holds l) cgSdProL_holds (cgA2Off_holds l) cgSep_holds
    (cgStab_holds l) ga s hs

theorem cgBlockA_tors (D : SdDatum l) (hl : l.Prime) (hrk : characterLiftRankFormula D) :
    ∀ (g : DatumQuotientGroup D) (a : ℕ), g ^ (l ^ a) = 1 → g = 1 :=
  cgSd_tors D hl hrk (quotientTotallyDisconnected_holds l) cgSdProL_holds (cgA2Off_holds l) cgSep_holds
    (cgStab_holds l) cgUnitOrd_holds

end G
end PadicSections
