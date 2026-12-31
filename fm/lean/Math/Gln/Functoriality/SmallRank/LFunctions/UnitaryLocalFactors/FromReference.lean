import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.ReferenceChoice
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.Hypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {σ0 : Sigma0 ψ n κ} {ℒ : LT E n}
def ConditionalOrderBound (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (φ : Datum σ0.S n b0) (v : RealSubfieldPlacesOutside σ0.S) (_ : FunctionalsOverPlaces (φ.F v))
    (_ _ : ZZ (φ.F v) → ℂ) (p : ℂ → ℂ) (fA fB : ℂ → LocalEvenUnitary n v.1 → FnL n v.1) : Prop :=
  (∃ σ 𝒲 z, InT m σ0 σ 𝒲 z) → SectionOrderBound (ψ.at v.1) (φ.F v) (φ.Z v) b0 p fA fB
theorem zetaIdentity_of_smul {v : V E} {𝔉 : FamilyOverPlaces n v} {ℓ : LTv n v} {y : ZZ 𝔉} {c : ℂ} {ℓA ℓB : ℂ → ℂ}
    {fA fB : ℂ → LocalEvenUnitary n v → FnL n v} {W : LocalOddUnitary n v → ℂ} {R : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (h : ZId 𝔉 ℓ y b0 (c * κ) ℓA ℓB fA (fun s => κ • fB s) W R) : ZId 𝔉 ℓ y b0 c ℓA ℓB fA fB W R :=
  ⟨h.1, fun s hs => by
    have := h.2 s hs
    rw [evenUnitaryZetaIntegral_smul] at this
    refine mul_left_cancel₀ hκ ?_
    linear_combination this⟩
theorem localConclusion_of_existsReference {φ : Datum σ0.S n b0} {Cand : Set (RealSubfieldPlacesOutside σ0.S)}
    (h : ExistsReferenceLocalPack (m := m) (ℒ := ℒ) φ Cand (ConditionalOrderBound m σ0 φ)) : ∃ pk : LocalPack m σ0 φ, pk.HasAdmissibleSections ℒ ∧ pk.LocalPropertiesAtZero ℒ := by
  obtain ⟨pk, -, hχ, hd⟩ := h
  refine ⟨pk, fun ξ hξ => ⟨(hd ξ hξ).choose⟩, hχ, fun ξ hξ => ?_⟩
  obtain ⟨d, hd⟩ := hd ξ hξ
  refine ⟨d, fun σ 𝒲 z h v hv W hW R hR hZ => ?_⟩
  obtain ⟨e1, e2, Λ, KN, KD, c31, κ, hκ, fB, e3, hx, e4⟩ := hd v hv
  obtain ⟨ec, hf⟩ := e4 σ
  have feh := hf 𝒲 z h
  rw [e1, e2, e3, ec] at hZ
  exact hx ⟨σ, 𝒲, z, h⟩ _ _ feh.g0 W hW _ (inv_ne_zero feh.2.2.2.1) R hR (zetaIdentity_of_smul hκ hZ)
end UnitaryLift.Pk
