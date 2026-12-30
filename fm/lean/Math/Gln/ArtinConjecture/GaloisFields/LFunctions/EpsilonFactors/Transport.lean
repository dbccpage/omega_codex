import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ParameterTransport
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.IsomorphismInvariance02
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.EpsilonPartCongruence
open ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem trp_of_iso {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w w' : RamanujanSelberg.Pl k} {r : ℕ}
    {σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') r} {σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r} (hi : σb.Iso σb') (h : IsConjugateTransport₂ σb' σ₂) : IsConjugateTransport₂ σb σ₂ := by
  obtain ⟨i, hi⟩ := iso_data hi
  obtain ⟨e, Tr, hc, hk, hT⟩ := h
  refine ⟨e, i.trans Tr, hc, hk, fun x y => ?_⟩
  simp only [LinearEquiv.trans_apply, ← hi, hT]

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs.EpsParT2 := by
  intro hP hT hC
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonOnSParameter.EpsParT
  intro k _ _ k' L K _ _ hS T r c w D N τ s
  obtain ⟨F, F₂, hF, hF₂, hx⟩ := hC k k' L K hS T r c w D N τ s
  refine ⟨F, F₂, hF, hF₂, ?_⟩
  intro t S hPt a ε rr hL
  constructor
  · intro σ hσ
    obtain ⟨S', a', ε', rr', σ', hPt', hL', hσ', hv⟩ := (hx t).1 ⟨S, a, ε, rr, σ, hPt, hL, hσ⟩
    rw [← hv]
    exact rankinSelbergEpsilon_iso D τ (hP k k' L K hS T r c t S S' hPt hPt' a ε rr a' ε' rr' hL hL' w σ σ' hσ hσ') s
  · intro σb σ₂ hb htr
    obtain ⟨S', a', ε', rr', σb', σ₂', hPt', hL', hb', htr', hv⟩ := (hx t).2 ⟨S, a, ε, rr, σb, σ₂, hPt, hL, hb, htr⟩
    have hi := hP k k' L K hS T r c t S S' hPt hPt' a ε rr a' ε' rr' hL hL' (conjOf w) σb σb' hb hb'
    rw [← hv]
    exact hT k w r σb σ₂ σ₂' htr (trp_of_iso hi htr') D N τ s

end ArtinGaloisProofs.EpsilonPartCongruence
