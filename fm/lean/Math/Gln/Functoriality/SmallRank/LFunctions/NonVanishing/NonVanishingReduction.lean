import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Conditional
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ExactUnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift UnitaryConverseTheorem.V UnitaryWhittaker.ShiftedNonvanishingConditional
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter k}

theorem exists_lift2X_lift3 (hE : TEntX) (h3 : TLift3) (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (l : AutomorphicTensorProduct.ArithProgressionWeights k) (hl : ∀ φ, 1 ≤ l.st φ) (hn : 1 ≤ n)
    (hu : Unr k) (hψ : ∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w) (m : BorelRadicalQuotientMeasure k n) (σ0 : Sigma0 ψ n κ) (hS1 : σ0.S1 = T.S1)
    (hc0 : ∀ w ∈ T.S1, LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k w) (σ0.τ0 w) = T.τ0 w) (hC : LocalComponentsDetermined) (hLF : RankinSelbergLocalFactorProperties) (hF : UnitaryCuspFamilyBoundExists)
    (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) (hUL : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ τ, IsLift 𝒲 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ) :
    ∃ ℒ : LT k n, UnitaryLift.Lift m σ0 ℒ ∧ Lift2X m σ0 ℒ ∧ FamilyMembersTempered m σ0 ∧ ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z →
      ∃ τ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)),
      AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ w β i δ, IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℒ σ w β i δ) := by
  by_cases hT : ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
  swap
  · refine ⟨fun _ _ _ _ _ => ⟨0, 0, 0, 0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim,
      fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim, fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim⟩
    iterate 4 exact fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim
    · exact fun σ 𝒲 z _ _ _ h => (hT ⟨σ, 𝒲, z, h⟩).elim
    · exact fun ρ _ => ⟨1, 1, differentiable_const _, differentiable_const _, one_ne_zero, one_ne_zero,
        fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim⟩
  obtain ⟨σd, 𝒲d, zd, hd⟩ := hT
  obtain ⟨τd, -⟩ := hUL σd 𝒲d zd hd
  have key : ∀ σ : Rep k n, ∃ (τ' : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))) (ℓ : ∀ w : Pl k, LTw n w), ∀ 𝒲 z, InT m σ0 σ 𝒲 z →
      IsLift 𝒲 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ' ∧ ∀ w β i δ, IsRankinSelbergLocalFactor (τ'.loc w) (AutomorphicTensorProduct.ψv w) δ (ℓ w β i δ) := fun σ => by
    by_cases h : ∃ 𝒲 z, InT m σ0 σ 𝒲 z
    · obtain ⟨𝒲, z, h⟩ := h
      obtain ⟨τ', hτ⟩ := hUL σ 𝒲 z h
      have ex : ∀ (w : Pl k) (β : Blocks n) (i : Fin β.r) (δ : SqInt w (β.B i)), ∃ l', IsRankinSelbergLocalFactor (τ'.loc w) (AutomorphicTensorProduct.ψv w) δ l' :=
        fun w β i δ => by
          have : Nonempty (β.B i) := let ⟨a, ha⟩ := β.surj i; ⟨⟨a, ha⟩⟩
          obtain ⟨θ, hθ, -, hb⟩ := hF k _ τ' w (by omega) hτ.unit
          obtain ⟨l', h1, -⟩ := hLF (WeilDeligneTheory.ptV k w) _ (τ'.loc w) (AutomorphicTensorProduct.ψv w) (β.B i) δ θ (by omega) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w)
            (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ' w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS τ' w (by omega)) hθ hb
          exact ⟨l', h1⟩
      choose ℓ hℓ using ex
      refine ⟨τ', ℓ, fun 𝒲' z' h' => ⟨?_, hℓ⟩⟩
      have e := hC k n ψ m σ 𝒲 𝒲' hn hu h.1 h.2.1 h.2.2.1 h'.2.2.1
      exact e ▸ hτ
    · exact ⟨τd, fun _ _ _ _ => ⟨0, 0, 0, 0⟩, fun 𝒲 z h' => (h ⟨𝒲, z, h'⟩).elim⟩
  choose τ ℓ hτ using key
  have hO : LOf m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ := fun σ 𝒲 z h => ⟨(hτ σ 𝒲 z h).1, fun w β i δ => by
    rw [hψ]; exact (hτ σ 𝒲 z h).2 w β i δ⟩
  refine ⟨ℓ, hLi k n κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ hn hu hψ hO, hE k n κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ hn hu hψ hO,
    h3 k n κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) τ ℓ hn hu hψ hO, fun σ 𝒲 z h => ⟨τ σ, ?_, (hτ σ 𝒲 z h).2⟩⟩
  have L := (hτ σ 𝒲 z h).1
  exact ⟨L.unit, L.conjSelfDual₂, wt_of l hl L.inf, fun w hw => cl_of h (hS1 ▸ hw) L.split (hc0 w hw)⟩

theorem exists_datum_with_lifts (hE : TEntX) (h3 : TLift3) (hUL : UnitaryBaseChange.ULiftK) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : StandardAdditiveCharacterExists) (hUE : UnramifiedCMComparison)
    (hF : UnitaryCuspFamilyBoundExists) (hLF : RankinSelbergLocalFactorProperties) (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ)
    (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (κ : ℝ) (hU : AutomorphicTensorProduct.IsUnramifiedCMField k) (hn : 1 ≤ n) : ∃ κ0 : ℕ, ∀ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) →
    ∃ (ψ : UnramifiedTraceCharacter k) (m : BorelRadicalQuotientMeasure k n) (σ0 : Sigma0 ψ n κ) (ℒ : LT k n), σ0.S = T.S ∧
      σ0.S1 = T.S1 ∧ UnitaryLift.Lift m σ0 ℒ ∧ Lift2X m σ0 ℒ ∧ FamilyMembersTempered m σ0 ∧ UnitaryConverseTheorem.V.LiftRetainedProperties T l m σ0 ℒ := by
  obtain ⟨hUnr, hcv⟩ := hUE k
  have u := hUnr hU
  obtain ⟨k0, hk0⟩ := hDS n κ
  obtain ⟨k1, hk1⟩ := hUL n hn
  refine ⟨max k0 k1 + 1, fun l hl => ?_⟩
  obtain ⟨ψ, hψ, hre⟩ := hP k
  obtain ⟨⟨m⟩, -⟩ := hG k n ψ u hn
  have b0 : ∀ φ, k0 ≤ l.st φ := fun φ => by have := hl φ; omega
  have b1 : ∀ φ, k1 ≤ l.st φ := fun φ => by have := hl φ; omega
  obtain ⟨σ0, hS1, hI, hc0⟩ := exSigma T hcv (hre n) k0 hk0 l b0
  obtain ⟨ℒ, hL, hL2, hL3, hτ⟩ := exists_lift2X_lift3 hE h3 T l (fun φ => by have := hl φ; omega) hn u hψ m σ0 hS1 hc0
    (_root_.UnitaryConverseTheorem.tComp hG) hLF hF hLi hS (hk1 k u κ ψ m σ0 (UnitaryConverseTheorem.V.progressionBasePoint l n) (sW l) (fun w => b1 _) hI)
  exact ⟨ψ, m, σ0, ℒ, S_eq T hcv σ0 hS1, hS1, hL, hL2, hL3, hτ⟩

theorem exists_twist_central_value_ne_zero {T : AutomorphicTensorProduct.Types k (2 * n + 1)} {l : AutomorphicTensorProduct.ArithProgressionWeights k} {m : BorelRadicalQuotientMeasure k n} {σ0 : Sigma0 ψ n κ} {ℒ : LT k n}
    {S : Finset (Pl k)} (hS : σ0.S = S) (hS1 : σ0.S1 = T.S1) (hL : UnitaryLift.Lift m σ0 ℒ) (hτ : UnitaryConverseTheorem.V.LiftRetainedProperties T l m σ0 ℒ)
    (h : ∀ (φ' : UnitaryLift.Datum σ0.S n b0) g κ', IsNiceWithTwistFactor m σ0 ℒ φ' g κ' → ExponentsAboveNegHalf φ' → InfGood ψ φ' → AsX φ' →
      ∃ σ 𝒲 z L, InT m σ0 σ 𝒲 z ∧ UnitaryLift.EntireFunctionalEquation ℒ φ' σ (fun s => g s * monomialTwistFactor σ0 κ' z) L ∧ L (1 / 2) ≠ 0)
    (φ : AutomorphicTensorProduct.Datum S n b0) {g κ'} (hN : TwistsHaveFunctionalEquation T l φ g κ') (h1 : ExponentsAboveNegHalf (ofIsobaricDatum φ)) (h2 : InfGood ψ (ofIsobaricDatum φ))
    (h3 : AsX (ofIsobaricDatum φ)) :
    ∃ τ z, AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0 := by
  subst hS
  obtain ⟨σ, 𝒲, z, L, hT, hF, hne⟩ := h _ g κ' (nice_of hS1 hL hτ φ hN) h1 h2 h3
  obtain ⟨τ, tw, hlf⟩ := hτ σ 𝒲 z hT
  refine ⟨τ, z, tw, fun g' L' hE => ?_⟩
  have a := functionalEquation_ofIsobaricDatum (S_stable σ0) φ ℒ σ hlf (hf_of (S_stable σ0) φ hL hT) hE
  have e : L' = L := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (a.1.differentiableOn.analyticOnNhd isOpen_univ)
      (hF.1.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := ((b0 + 3 : ℝ) : ℂ)) ?_
    have : {s : ℂ | b0 + 2 < s.re} ∈ 𝓝 (((b0 + 3 : ℝ) : ℂ)) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    filter_upwards [this] with s hs
    have hs' : b0 + 2 ≤ s.re := le_of_lt hs
    exact ((a.2.2 s hs').1).trans ((hF.2.2 s hs').1).symm
  rw [e]; exact hne

theorem nonvanishingUnramifiedCM_of_localFactors (h58 : ExactLiftProperty) (hE : TEntX) (h3 : TLift3) (hUL : UnitaryBaseChange.ULiftK) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : StandardAdditiveCharacterExists)
    (hUE : UnramifiedCMComparison) (hF : UnitaryCuspFamilyBoundExists) (hLF : RankinSelbergLocalFactorProperties) (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : NonvanishingUnramifiedCM := by
  intro k _ _ n T b0 hU hn hp hb
  obtain ⟨κ, hκ⟩ := h58 n (Module.finrank ℚ k) T.S1.card b0 hn hb
  obtain ⟨κ0, h⟩ := exists_datum_with_lifts hE h3 hUL hDS hG hP hUE hF hLF hLi hS k n T κ hU hn
  refine ⟨κ0, fun l hl φ hN hLow hAs hI => ?_⟩
  obtain ⟨ψ, m, σ0, ℒ, hSe, hS1, hL, hL2, hL3, hτ⟩ := h l hl
  obtain ⟨g, κ', hN⟩ := hN
  exact exists_twist_central_value_ne_zero hSe hS1 hL hτ (fun φ' g κ' hW a b c => hκ κ le_rfl k ((hUE k).1 hU) rfl ψ m σ0 ℒ (by rw [hS1]) hL hL2 hL3
    φ' g κ' hW a b c) φ hN hLow (hI ψ) hAs
end CyclicBaseChange.ExactUnitaryLift
