import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.LiftWeights
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FlathComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
section
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.V
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter k}

theorem exRep (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (w : Pl k) : ∃ ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv k w)),
    w ∈ T.S1 → AutomorphicRepresentationsGL.SC ρ ∧ LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k w) ρ = T.τ0 w := by
  by_cases hw : w ∈ T.S1
  · obtain ⟨⟨m, σ, h1, h2⟩, h3⟩ := T.cu w hw
    have hm : m = 2 * n + 1 := by
      have := LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := WeilDeligneTheory.ptV k w) h1.2.1
      rw [h2, h3, Fintype.card_fin] at this
      exact this.symm
    subst hm
    exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
  · exact ⟨{ Y := PUnit, π := 1 }, fun h => (hw h).elim⟩

theorem exSigma (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (hcv : ∀ w : Pl k, AutomorphicTensorProduct.cv w = cP w)
    (hre : ∀ w : AutomorphicRepresentationsGL.CP k, ∃ c : ℂ, c ≠ 0 ∧ ψ.re (n := n) w = UnitaryWhittaker.unitaryGenericCharacter n c c) (k0 : ℕ)
    (hDS : ∀ kk ≥ k0, ∀ (a : ℤ) (c c' : ℂ), c ≠ 0 → c' ≠ 0 → ∀ e : (Fin n ⊕ Fin n) ⊕ Unit ≃ Fin (2 * n + 1),
      ∃ σ : URep (UnitaryWhittaker.UC (UnitaryWhittaker.SGc n)), UnitaryWhittaker.InfChar σ (fun i => (a : ℂ) + (kk : ℂ) * (e i : ℕ)) ∧ UnitaryWhittaker.Decay σ κ ∧
        UnitaryWhittaker.Gen σ (UnitaryWhittaker.NGc n) (UnitaryWhittaker.unitaryGenericCharacter n c c'))
    (l : AutomorphicTensorProduct.ArithProgressionWeights k) (hl : ∀ φ, k0 ≤ l.st φ) : ∃ σ0 : Sigma0 ψ n κ, σ0.S1 = T.S1 ∧
      (∀ w, UnitaryWhittaker.InfChar (σ0.re w) fun i => apL n (progressionBasePoint l n w) (sW l w) (ixE n i)) ∧
      ∀ w ∈ T.S1, LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k w) (σ0.τ0 w) = T.τ0 w := by
  have hr : ∀ w : AutomorphicRepresentationsGL.CP k, ∃ r : URep (UnitaryLift.RealOddUnitary n), UnitaryWhittaker.InfChar r (fun i => apL n (progressionBasePoint l n w) (sW l w) (ixE n i)) ∧
      UnitaryWhittaker.Decay r κ ∧ UnitaryWhittaker.Gen r (UnitaryLift.OddUnitaryBorelRadical n ℂ) (ψ.re w) := fun w => by
    obtain ⟨c, c0, hc⟩ := hre w
    obtain ⟨r, h1, h2, h3⟩ := hDS (sW l w) (hl _) (progressionBasePoint l n w) c c c0 c0 (ixE n)
    exact ⟨r, h1, h2, by rw [hc]; exact h3⟩
  choose re h1 h2 h3 using hr
  choose τ0 ht using exRep T
  exact ⟨{ re := re, decay := h2, gen := h3, S1 := T.S1, ne := T.ne, sp := fun w hw => hcv w ▸ T.sp w hw,
           τ0 := τ0, sc := fun w hw => (ht w hw).1 }, rfl, h1, fun w hw => (ht w hw).2⟩

theorem S_eq (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (hcv : ∀ w : Pl k, AutomorphicTensorProduct.cv w = cP w) (σ0 : Sigma0 ψ n κ) (h : σ0.S1 = T.S1) :
    σ0.S = T.S := Finset.ext fun w => by simp [Sigma0.S, AutomorphicTensorProduct.Types.S, h, hcv]

theorem S_stable (σ0 : Sigma0 ψ n κ) (w : Pl k) (h : w ∉ σ0.S) : cP w ∉ σ0.S := by
  simp only [Sigma0.S, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at h ⊢
  refine ⟨fun e => h.2 _ e (AutomorphyLiftingStatement.cPl_cPl w), fun u hu e => h.1 ?_⟩
  have : u = w := by simpa [AutomorphyLiftingStatement.cPl_cPl] using congrArg cP e
  exact this ▸ hu

theorem hf_of {S : Finset (Pl k)} (hc : ∀ w, w ∉ S → cP w ∉ S) (φ : AutomorphicTensorProduct.Datum S n b0) {m : BorelRadicalQuotientMeasure k n}
    {σ0 : Sigma0 ψ n κ} {ℒ : LT k n} (hL : Lift m σ0 ℒ) {σ 𝒲 z} (hT : InT m σ0 σ 𝒲 z) :
    ∀ᶠ x : SymplecticTransfer.Pf k S in cofinite, ∀ i, (lfx φ (ℒ σ) x i).c = 1 ∧ (lfx φ (ℒ σ) x i).k = 0 := by
  filter_upwards [ev_orb (S := S) (hL.good σ 𝒲 z hT), φ.unr, ev_conj hc φ.unr] with x h1 h2 h3 i
  have hU : IsUnramifiedFamily ((ofIsobaricDatum φ).F (vf hc x)) := fun w => by
    rcases placeOver_eq_or_eq_conj (⟨x.1, self_mem x.1⟩ : Ov (vf hc x).1) w with rfl | rfl
    · exact h2
    · exact h3
  obtain ⟨W, -, t, -, -, hlu⟩ := h1.2
  choose χ hχ using fun w => LocalHarmonicAnalysis.Sph.exists_sat (hU w).1
  have := hlu ((ofIsobaricDatum φ).F (vf hc x)) (fun j => χ j.1 j.2) hU (fun w => hχ w)
    ⟨(⟨x.1, self_mem x.1⟩ : Ov (vf hc x).1), i⟩
  exact ⟨this.1, this.2.1⟩

theorem exL (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (l : AutomorphicTensorProduct.ArithProgressionWeights k) (hl : ∀ φ, 1 ≤ l.st φ) (hn : 1 ≤ n) (hu : Unr k)
    (hψ : ∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w) (m : BorelRadicalQuotientMeasure k n) (σ0 : Sigma0 ψ n κ) (hS1 : σ0.S1 = T.S1)
    (hc0 : ∀ w ∈ T.S1, LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k w) (σ0.τ0 w) = T.τ0 w) (hC : LocalComponentsDetermined) (hLF : RankinSelbergLocalFactorProperties) (hF : UnitaryCuspFamilyBoundExists)
    (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) (hUL : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ τ, IsLift 𝒲 (progressionBasePoint l n) (sW l) τ) :
    ∃ ℒ : LT k n, Lift m σ0 ℒ ∧ ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ τ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)), AutomorphicTensorProduct.TwZ T l τ z ∧
      ∀ w β i δ, IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℒ σ w β i δ) := by
  by_cases hT : ∃ σ 𝒲 z, InT m σ0 σ 𝒲 z
  swap
  · refine ⟨fun _ _ _ _ _ => ⟨0, 0, 0, 0⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim⟩
    iterate 4 exact fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim
    · exact fun σ 𝒲 z _ _ _ h => (hT ⟨σ, 𝒲, z, h⟩).elim
    · exact fun ρ _ => ⟨1, 1, differentiable_const _, differentiable_const _, one_ne_zero, one_ne_zero,
        fun σ 𝒲 z h => (hT ⟨σ, 𝒲, z, h⟩).elim⟩
  obtain ⟨σd, 𝒲d, zd, hd⟩ := hT
  obtain ⟨τd, -⟩ := hUL σd 𝒲d zd hd
  have key : ∀ σ : Rep k n, ∃ (τ' : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))) (ℓ : ∀ w : Pl k, LTw n w), ∀ 𝒲 z, InT m σ0 σ 𝒲 z →
      IsLift 𝒲 (progressionBasePoint l n) (sW l) τ' ∧ ∀ w β i δ, IsRankinSelbergLocalFactor (τ'.loc w) (AutomorphicTensorProduct.ψv w) δ (ℓ w β i δ) := fun σ => by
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
  refine ⟨ℓ, hLi k n κ ψ m σ0 (progressionBasePoint l n) (sW l) τ ℓ hn hu hψ fun σ 𝒲 z h => ⟨(hτ σ 𝒲 z h).1, fun w β i δ => ?_⟩,
    fun σ 𝒲 z h => ⟨τ σ, ?_, (hτ σ 𝒲 z h).2⟩⟩
  · rw [hψ]; exact (hτ σ 𝒲 z h).2 w β i δ
  · have L := (hτ σ 𝒲 z h).1
    exact ⟨L.unit, L.conjSelfDual₂, wt_of l hl L.inf, fun w hw => cl_of h (hS1 ▸ hw) L.split (hc0 w hw)⟩
end UnitaryConverseTheorem.V
end
end
section
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.V
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift
section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter k}
  {T : AutomorphicTensorProduct.Types k (2 * n + 1)} {l : AutomorphicTensorProduct.ArithProgressionWeights k} {m : BorelRadicalQuotientMeasure k n} {σ0 : Sigma0 ψ n κ} {ℒ : LT k n}

def LiftRetainedProperties (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (l : AutomorphicTensorProduct.ArithProgressionWeights k) (m : BorelRadicalQuotientMeasure k n) (σ0 : Sigma0 ψ n κ) (ℒ : LT k n) : Prop :=
  ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ τ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)), AutomorphicTensorProduct.TwZ T l τ z ∧
    ∀ w β i δ, IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℒ σ w β i δ)

def TwistsHaveFunctionalEquation (T : AutomorphicTensorProduct.Types k (2 * n + 1)) (l : AutomorphicTensorProduct.ArithProgressionWeights k) {S : Finset (Pl k)} (φ : AutomorphicTensorProduct.Datum S n b0) (g : ℂ → ℂ)
    (κ' : Pl k → ℤ) : Prop :=
  ∀ τ z, AutomorphicTensorProduct.TwZ T l τ z → ∃ E, φ.IsFunctionalEquationContinuation τ (fun s => g s * ∏ w ∈ T.S1, (qv w : ℂ) ^ (-(κ' w * z w))) E

theorem nice_of (hS1 : σ0.S1 = T.S1) (hL : Lift m σ0 ℒ) (hτ : LiftRetainedProperties T l m σ0 ℒ) (φ : AutomorphicTensorProduct.Datum σ0.S n b0) {g κ'}
    (hN : TwistsHaveFunctionalEquation T l φ g κ') : IsNiceWithTwistFactor m σ0 ℒ (ofIsobaricDatum φ) g κ' := fun σ 𝒲 z hT => by
  obtain ⟨τ, tw, hlf⟩ := hτ σ 𝒲 z hT
  obtain ⟨E, hE⟩ := hN τ z tw
  refine ⟨E, ?_⟩
  have e : (fun s => g s * monomialTwistFactor σ0 κ' z) = fun s => g s * ∏ w ∈ T.S1, (qv w : ℂ) ^ (-(κ' w * z w)) := by
    simp only [monomialTwistFactor, hS1]
  rw [e]
  exact functionalEquation_ofIsobaricDatum (S_stable σ0) φ ℒ σ hlf (hf_of (S_stable σ0) φ hL hT) hE

theorem concl_of {S : Finset (Pl k)} (hS : σ0.S = S) (hS1 : σ0.S1 = T.S1) (hψ : ∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w)
    (hL : Lift m σ0 ℒ) (hτ : LiftRetainedProperties T l m σ0 ℒ) (h : ∀ φ' : UnitaryLift.Datum σ0.S n b0, Nice m σ0 ℒ φ' → UnitaryConverseTheorem.Concl (φ'.P ψ))
    (φ : AutomorphicTensorProduct.Datum S n b0) {g κ'} (hN : TwistsHaveFunctionalEquation T l φ g κ') : UnitaryConverseTheorem.Concl φ.P := by
  subst hS
  have e : φ.P = (ofIsobaricDatum φ).P ψ := funext fun v => by
    show _ = (φ.fam v).FamilyWhittakerModel (ψ.loc v.1) (φ.z v)
    rw [hψ]; rfl
  rw [e]
  exact h _ ⟨g, κ', nice_of hS1 hL hτ φ hN⟩

theorem exists_twist_central_value_ne_zero₂ {S : Finset (Pl k)} (hS : σ0.S = S) (hS1 : σ0.S1 = T.S1) (hL : Lift m σ0 ℒ) (hτ : LiftRetainedProperties T l m σ0 ℒ)
    (h : ∀ (φ' : UnitaryLift.Datum σ0.S n 0) g κ', IsNiceWithTwistFactor m σ0 ℒ φ' g κ' → InfGood ψ φ' → AsaiLFunctionLowerBound ψ φ' →
      ∃ σ 𝒲 z L, InT m σ0 σ 𝒲 z ∧ UnitaryLift.EntireFunctionalEquation ℒ φ' σ (fun s => g s * monomialTwistFactor σ0 κ' z) L ∧ L (1 / 2) ≠ 0)
    (φ : AutomorphicTensorProduct.Datum S n 0) {g κ'} (hN : TwistsHaveFunctionalEquation T l φ g κ') (h1 : InfGood ψ (ofIsobaricDatum φ)) (h2 : AsaiLFunctionLowerBound ψ (ofIsobaricDatum φ)) :
    ∃ τ z, AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0 := by
  subst hS
  obtain ⟨σ, 𝒲, z, L, hT, hF, hne⟩ := h _ g κ' (nice_of hS1 hL hτ φ hN) h1 h2
  obtain ⟨τ, tw, hlf⟩ := hτ σ 𝒲 z hT
  refine ⟨τ, z, tw, fun g' L' hE => ?_⟩
  have a := functionalEquation_ofIsobaricDatum (S_stable σ0) φ ℒ σ hlf (hf_of (S_stable σ0) φ hL hT) hE
  have e : L' = L := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (a.1.differentiableOn.analyticOnNhd isOpen_univ)
      (hF.1.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 3) ?_
    have : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs
    have hs' : (0 : ℝ) + 2 ≤ s.re := by
      have : 2 < s.re := hs
      linarith
    exact ((a.2.2 s hs').1).trans ((hF.2.2 s hs').1).symm
  rw [e]; exact hne
end

def LiftOverCMFields : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k0 : ℕ, ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E], Unr E →
  ∀ (κ : ℝ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ), (∀ w, k0 ≤ k w) →
  (∀ w, UnitaryWhittaker.InfChar (σ0.re w) fun i => apL n (a w) (k w) (ixE n i)) →
  ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∃ τ, IsLift 𝒲 a k τ

theorem pack (hUL : LiftOverCMFields) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : StandardAdditiveCharacterExists) (hUE : UnramifiedCMComparison) (hF : UnitaryCuspFamilyBoundExists) (hLF : RankinSelbergLocalFactorProperties)
    (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : AutomorphicTensorProduct.Types k (2 * n + 1))
    (κ : ℝ) (hU : AutomorphicTensorProduct.IsUnramifiedCMField k) (hn : 1 ≤ n) : ∃ κ0 : ℕ, ∀ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) →
    ∃ (ψ : UnramifiedTraceCharacter k) (m : BorelRadicalQuotientMeasure k n) (σ0 : Sigma0 ψ n κ) (ℒ : LT k n), (∀ w, ψ.loc w = AutomorphicTensorProduct.ψv w) ∧ σ0.S = T.S ∧
      σ0.S1 = T.S1 ∧ Lift m σ0 ℒ ∧ LiftRetainedProperties T l m σ0 ℒ := by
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
  obtain ⟨ℒ, hL, hτ⟩ := exL T l (fun φ => by have := hl φ; omega) hn u hψ m σ0 hS1 hc0 (tComp hG) hLF hF hLi hS
    (hk1 k u κ ψ m σ0 (progressionBasePoint l n) (sW l) (fun w => b1 _) hI)
  exact ⟨ψ, m, σ0, ℒ, hψ, S_eq T hcv σ0 hS1, hS1, hL, hτ⟩

theorem conv' (hA : UnitaryLiftTheorem) (hUL : LiftOverCMFields) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : StandardAdditiveCharacterExists) (hUE : UnramifiedCMComparison) (hF : UnitaryCuspFamilyBoundExists)
    (hLF : RankinSelbergLocalFactorProperties) (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : AutomorphicTensorProduct.Conv := by
  intro k _ _ n T b0 hU hn hp hb
  obtain ⟨κ, hκ⟩ := hA n (Module.finrank ℚ k) T.S1.card b0 hn hb
  obtain ⟨κ0, h⟩ := pack hUL hDS hG hP hUE hF hLF hLi hS k n T κ hU hn
  refine ⟨κ0, fun l hl φ hN => ?_⟩
  obtain ⟨ψ, m, σ0, ℒ, hψ, hSe, hS1, hL, hτ⟩ := h l hl
  obtain ⟨g, κ', hN⟩ := hN
  exact concl_of hSe hS1 hψ hL hτ (hκ κ le_rfl k ((hUE k).1 hU) rfl ψ m σ0 ℒ (by rw [hS1]) hL) φ hN

theorem nonVan0' (h58 : Lemma58) (hUL : LiftOverCMFields) (hDS : UnitaryWhittaker.ExistsGenericUnitaryRepLargeStepTwoConst) (hG : UnitaryWhittaker.EndGlob) (hP : StandardAdditiveCharacterExists) (hUE : UnramifiedCMComparison)
    (hF : UnitaryCuspFamilyBoundExists) (hLF : RankinSelbergLocalFactorProperties) (hLi : LocalFactorsLiftProperties) (hS : RankinSelbergTheory.Sha) : NonVan0 := by
  intro k _ _ n T hU hn hp
  obtain ⟨κ, hκ⟩ := h58 n (Module.finrank ℚ k) T.S1.card hn
  obtain ⟨κ0, h⟩ := pack hUL hDS hG hP hUE hF hLF hLi hS k n T κ hU hn
  refine ⟨κ0, fun l hl φ hN hI => ?_⟩
  obtain ⟨ψ, m, σ0, ℒ, hψ, hSe, hS1, hL, hτ⟩ := h l hl
  obtain ⟨g, κ', hN⟩ := hN
  exact exists_twist_central_value_ne_zero₂ hSe hS1 hL hτ (hκ κ le_rfl k ((hUE k).1 hU) rfl ψ m σ0 ℒ (by rw [hS1]) hL) φ hN (hI ψ).1 (hI ψ).2
end UnitaryConverseTheorem.V
end
end
