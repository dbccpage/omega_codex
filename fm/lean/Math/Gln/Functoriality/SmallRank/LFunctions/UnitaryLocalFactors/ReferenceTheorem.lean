import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.Hypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
theorem exists_referenceLocalPack (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hb0 : 0 ≤ b0) (hU : Unr E) (hL : Lift m σ0 ℒ)
    (h31 : GammaFactorProportionality m σ0 ℒ) {Cand : Set (RealSubfieldPlacesOutside σ0.S)} (hCand : Cand.Infinite) {X} (hP : BadPlaceHypotheses (m := m) φ Cand X) :
    ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand X := by
  by_cases h𝒯 : ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
  · obtain ⟨σ', 𝒲', z', h'⟩ := h𝒯
    exact exists_referenceLocalPack_of_lift H φ n1 hb0 hU hL h31 hCand hP h'
  · exact exists_referenceLocalPack_without_lift H φ n1 hb0 hU hCand hP h𝒯
theorem badPlace_localPackage_hypotheses (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hU : Unr E) (Cand : Set (RealSubfieldPlacesOutside σ0.S)) :
    BadPlaceHypotheses (m := m) φ Cand fun _ _ _ _ _ _ _ => True := by
  refine ⟨fun v Λ hJ KN KD lN lK nK => ?_, fun v _ Λ hJ KN KD lN lK nK _ => ?_⟩ <;>
  · have P := place H n1 hU ψ v.1 (φ.F v)
    obtain ⟨p, lp, p0, gen, h⟩ := loc_bad P.2.1 hJ (P.2.2.2.1 Λ hJ) P.2.2.2.2.1 (fun j => φ.bd _ _) lN lK nK
    exact ⟨p, gen, lp, p0, h _⟩
theorem exists_localPack_valid (H : Hyps) (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hb0 : 0 ≤ b0) (hU : Unr E) (hL : Lift m σ0 ℒ)
    (h31 : GammaFactorProportionality m σ0 ℒ) : ∃ pk : LocalPack m σ0 φ, pk.HasAdmissibleSections ℒ := by
  have hinf : (Set.univ : Set (RealSubfieldPlacesOutside σ0.S)).Infinite := by
    have := (pkCof E σ0.S n b0 φ ψ S_closed).2.2
    exact Set.infinite_univ
  obtain ⟨pk, -, -, hd⟩ := exists_referenceLocalPack H φ n1 hb0 hU hL h31 hinf (badPlace_localPackage_hypotheses H φ n1 hU Set.univ)
  exact ⟨pk, fun ξ hξ => let ⟨d, _⟩ := hd ξ hξ; ⟨d⟩⟩
end UnitaryLift.Pk
