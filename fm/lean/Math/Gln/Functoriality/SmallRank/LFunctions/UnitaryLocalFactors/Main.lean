import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.FromReference
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.ReferenceTheorem
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
theorem tPack58 (H : Hyps) : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ b0 : ℝ) (ψ : UnramifiedTraceCharacter E)
    (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) (φ : Datum σ0.S n b0), 1 ≤ n → 0 ≤ b0 → Unr E →
    Lift m σ0 ℒ → GammaFactorProportionality m σ0 ℒ → IsTemperedDatum₂ φ → InfGood ψ φ → ∃ pk : LocalPack m σ0 φ, pk.HasAdmissibleSections ℒ ∧ pk.LocalPropertiesAtZero ℒ := by
  intro E _ _ _ n κ b0 ψ m σ0 ℒ φ n1 hb0 hU hL h31 hT hG
  let Cand : Set (RealSubfieldPlacesOutside σ0.S) := {v | Odd (ψ.at v.1) ∧ Split v.1 ∧ IsUnramifiedFamily (φ.F v) ∧ ∃ χ, IsSat (φ.F v) χ ∧
    ∀ w i j, yV (φ.F v) χ (φ.Z v) w i * yV (φ.F v) χ (φ.Z v) (cO w) j ≠ 1}
  have hc := (pkCof E σ0.S n b0 φ ψ S_closed).1
  have hCand : Cand.Infinite := by
    refine (hG.sdiff (eventually_cofinite.1 hc)).mono ?_
    rintro v ⟨⟨hs, hu, χ, h1, h2⟩, hb⟩
    exact ⟨(not_not.1 hb).1, hs, hu, χ, h1, h2⟩
  have hy0 : ∀ (v : RealSubfieldPlacesOutside σ0.S) j, (φ.Z v j).re = 0 := fun v j => hT _ _
  have hP : BadPlaceHypotheses (m := m) φ Cand (ConditionalOrderBound m σ0 φ) := by
    refine ⟨fun v Λ hJ KN KD lN lK nK => ?_, fun v hv Λ hJ KN KD lN lK nK hrel => ?_⟩
    · have P := place H n1 hU ψ v.1 (φ.F v)
      obtain ⟨p, gen, lp, p0, hL⟩ := lp_bad n1 P.2.1 hJ (P.2.2.2.1 Λ hJ) P.2.2.2.2.1 (fun j => φ.bd _ _) (hy0 v) lN lK nK
      exact ⟨p, gen, lp, p0, hL.mono fun _ _ h _ => h⟩
    · have P := place H n1 hU ψ v.1 (φ.F v)
      obtain ⟨ho, hs, hu, χ, h1, h2⟩ := hv
      exact exists_laurent_ne_zero_locPk P.2.1 hJ (P.2.2.2.1 Λ hJ) P.2.2.2.2.1 (fun j => φ.bd _ _) (hy0 v) ho hu hs P.2.2.2.2.2.1
        (H.ms E n v.1 (ψ.at v.1) n1 P.1 (φ.F v) ⊥) h1 h2 lN lK nK hrel
  exact localConclusion_of_existsReference (exists_referenceLocalPack H φ n1 hb0 hU hL h31 hCand hP)
end UnitaryLift.Pk
end
end
section
set_option linter.unusedSectionVars false
namespace UnitaryLift
theorem tPack (hOK : UnramifiedAdditiveDatumAll) (hIw : IwasawaPropertiesAll) (hFl : FlatFamiliesAll) (hCSL : CasselmanShalikaFamiliesAll) (hSec : SectionPropertiesAll) (hRat : IntertwiningRationalityAll) (hMs : SphericalIntertwiningFactorAll)
    (h22a : LocalZetaIntegralRationalAll) (h22c : ZetaSphericalSectionAll) (h23 : UnramifiedZetaIntegralAll) (h24 : ExistsGammaFactorAll) (hUnr : UnramifiedFamilyComputation) (hComp : LocalComponentsDetermined) (hNV : NonvanishingStatement)
    (hSph : TSphOne) (hTw : TTw) : LocalFactorPackage := by
  intro E _ _ _ n κ b0 ψ m σ0 ℒ φ n1 hb0 hU hL h31
  have H : Pk.Hyps := ⟨hOK, hIw, hFl, hCSL, hSec, hRat, hMs, h22a, h22c, h23, h24, hUnr, hComp, hNV, hSph, hTw⟩
  exact ⟨Pk.exists_localPack_valid H φ n1 hb0 hU hL h31, fun hT hG => Pk.tPack58 H E n κ b0 ψ m σ0 ℒ φ n1 hb0 hU hL h31 hT hG⟩
end UnitaryLift
end
