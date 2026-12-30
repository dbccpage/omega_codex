import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.GenericCorrespondingPoint
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.Uniqueness

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CurveInvolutionExistence

def InvCore : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic → ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h →
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → I1 k C T π → ∀ (N : ℕ) (c : ZarhinThetaJacobians.ThetaQuotientGroup T), N ≠ 0 →
    (∀ V : C.CurvePlace₂, ∃ V' : C.CurvePlace₂, N • (π V + π V') = c) →
  ∀ P V' : C.CurvePlace₂, C.IsGenericPointOver (k0 k k Ω) P → C.IsGenericPointOver (k0 k k Ω) V' → N • (π P + π V') = c →
  ∀ σ : Ω ≃ₐ[k] Ω, (∀ a ∈ k0 k k Ω, σ a = a) → C.gp σ P = V' →
    ∃ γ ∈ RationalAutomorphisms k C, B.HPlace.push (ka γ) P = V'

theorem involutionOfConstantSum_of (hGv : GenericValuesStatement) (hC0 : C0) (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) (hPc : GaloisActionFirstClause) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement)
    (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hCore : InvCore) : CurveInvolutionConjugation.InvolutionOfConstantSum := by
  intro p k Ω _ _ _ hp hU C hC hMd h T hT π hπ hI N c hN hc
  have hCl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (hC0 p k k Ω hp hU).1
  obtain ⟨P, hP⟩ := CurveAutomorphismUniqueness.exists_generic_point₂ hGv hp hU hC
  obtain ⟨V', hPV⟩ := hc P
  have hV' := GenericPartnerPoint.partner_gen hC0 hGn hPv hPc hp hU hC hT hπ hI hN hc hP hPV
  obtain ⟨σ, hσ, hσP⟩ := GenericPartnerPoint.sigma_ex hXt hp hU hC hCl hP hV'
  obtain ⟨γ, hγA, hγP⟩ := hCore p k Ω hp hU C hC hMd h T hT π hπ hI N c hN hc P V' hP hV' hPV σ hσ hσP
  refine ⟨γ, hγA, ?_⟩
  exact GenericToAll.ext_all hC0 hXt hJR hAu0 hDe hp hU hC hT hπ hI hN hc hγA hP (by rw [hγP]; exact hPV)

end CurveInvolutionExistence

end PadicSections.G.Mv
