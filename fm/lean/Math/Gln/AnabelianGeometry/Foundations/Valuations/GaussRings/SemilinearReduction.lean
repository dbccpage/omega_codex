import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRings.ReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.GaussValuationStable
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.MarkedPlacesStable
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfAction.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G
namespace SemilinearGaussReduction

open B

theorem semilinear_automorphism_reduction : GaussRingReduction.ActionReducesModGaussRing := by
  intro p l n g hp hl hpl ka K _ _ _ _ _ hK L A _ _ _ _ S hC t u W hu hG huniq L' A' _ _ _ _ S' r be hR
    g₁ σL hσ hSi ht hgu gh hgh
  have hc0 : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hc : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨hC', hr, hk, hconst, hon, honto, hDe, hbe, hcusp⟩ := hR
  have hW : W.comap gh.toRingHom = W := GaussRingComap.gaussValuation_stable_under_action u t W hG huniq g₁ σL hσ ht hgu gh hgh
  have hTow : twTowHyp (HR.kF (K := K) p) L' A' l (Set.range S') :=
    ⟨HR.FrobeniusFixedConstants.isAlgClosed_constantField hp hc, HR.FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hc, hC'.1, hC'.2.2.2.2.1,
      hC'.2.2.2.2.2, hl, ConstantFieldCharacteristic.l_ne hc hp hl hpl, hC'.2.2.2.1⟩
  have hKS := ActionPreservesCusps.keepsS r hr hk gh hW σL hgh hon honto hTow hp hc u g₁ hσ hSi hG.1 hconst be hDe
    hbe hcusp
  refine ⟨hW, ReducedAutomorphismAction.phb r hr hk gh hW, ?_, hKS, ?_, ?_, ?_⟩
  · intro a h
    exact (ReducedActionConjugation.ph_apply r hr hk gh hW a h).symm
  · intro σ σ' hc'
    exact ReducedActionConjugation.conj_compatible_continuousMulEquiv r hr hk gh hW be hDe hbe σ σ' hc'
  · intro d hFr hfin
    refine ⟨⟨d, hFr.1, by rw [ConstantFieldCharacteristic.ringChar_constantField hc]⟩, ReducedAutomorphismInvariance.ph_keep r hr hk gh hW σL hgh hon honto,
      ReducedAutomorphismInvariance.ph_symm_keep r hr hk gh hW σL hgh hon honto, fun c => ?_,
      InertiaOrbitAction.orbit r hr hk gh hW σL hgh honto hfin, fun W'' => ?_⟩
    · rw [ReducedAutomorphismInvariance.reduced_action_on_constants r hr hk gh hW σL hgh hp hc u g₁ hσ hG.1 hconst c]
      have : (⟨g₁ c, ConstantFieldCharacteristic.galois_apply_mem_constantField₂ g₁ hp hc c⟩ : HR.kF (K := K) p) = c ^ (p ^ d) := by
        apply Subtype.ext
        show g₁ (c : HE.Cl K) = ((c ^ (p ^ d) : HR.kF (K := K) p) : HE.Cl K)
        rw [ConstantFieldCharacteristic.frobenius_apply_constantField₂ hp hc g₁ u d hFr c]
        simp
      rw [this, map_pow, map_pow]
    · rw [InertiaOrbitAction.overRange_iff, InertiaOrbitAction.overRange_iff]
      exact exists_congr (fun i => hKS i W'')
  · intro _ hv
    exact InertiaOrbitAction.inert r hr hk gh hW σL hgh honto hv

end SemilinearGaussReduction
end G
end PadicSections
