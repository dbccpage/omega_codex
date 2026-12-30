import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.NonvanishingPoints

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCubeFunction

open ThetaCubeIdentity

theorem phi (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hGv : GenericValuesStatement) (hJ8L : J8L) (p : ℕ) (K k Ω : Type) [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (π π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : Mor k C T π) (hπ' : Mor k C T π')
    (a b β : T.M) (hex : ∃ (V : C.CurvePlace₂) (y y' : T.M), π V = ZarhinThetaJacobians.cl T y ∧ π' V = ZarhinThetaJacobians.cl T y' ∧
      dn T a b β y y' ≠ 0) :
    ∃ φ : C.F, ∀ (V : C.CurvePlace₂) (y y' : T.M), π V = ZarhinThetaJacobians.cl T y → π' V = ZarhinThetaJacobians.cl T y' →
      dn T a b β y y' ≠ 0 → φ ∈ V.1 ∧ C.vl V φ = nm T a b β y y' / dn T a b β y y' := by
  obtain ⟨V₀, z₀, z₀', hV₀, hV₀', hne⟩ := hex
  obtain ⟨L, hL, hFx⟩ := exists_closed_field_fixing_finset hp hU hT {a, b, β}
  have ha : T.IsFixedOverSubfield L a := hFx a (by simp)
  have hb : T.IsFixedOverSubfield L b := hFx b (by simp)
  have hβ : T.IsFixedOverSubfield L β := hFx β (by simp)
  have hkL : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have up : ∀ z, T.IsFixedOverSubfield (k0 K k Ω) z → T.IsFixedOverSubfield L z := fun z hz σ hσ => hz σ (fun c hc => hσ c (hkL hc))
  obtain ⟨x, x', hx, hx', hn, hd⟩ := ThetaDoubleShift.exists_fixed_numerator_denominator_ne_zero hp hT a b β
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hC L).1 hL.2
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π P)
  obtain ⟨y₀', hy₀'⟩ := QuotientAddGroup.mk_surjective (π' P)
  have hy : π P = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  have hy' : π' P = ZarhinThetaJacobians.cl T y₀' := hy₀'.symm
  have spec : ∀ (V : C.CurvePlace₂) (y y' : T.M), π V = ZarhinThetaJacobians.cl T y → π' V = ZarhinThetaJacobians.cl T y' →
      ∃ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
        s.IsSpecializationOver L ∧ s.IsSpecializationOver (k0 K k Ω) ∧ C.IsCurveReductionAlong (k0 K k Ω) s u rd rp ∧ rp P = V ∧
        y - T.red s y₀ ∈ T.Λ ∧ y' - T.red s y₀' ∈ T.Λ := by
    intro V y y' hV hV'
    obtain ⟨s, u, rd, rp, hsL, hsk, hR, hrp, hl⟩ := exists_specialization_reduction_to_place hp hU hC hπ hXt hJR hL hP hy V y hV
    refine ⟨s, u, rd, rp, hsL, hsk, hR, hrp, hl, ?_⟩
    have h2 := (hπ' P y₀' hy').2.2 s u rd rp hsk hR
    rw [hrp, hV'] at h2
    have := (QuotientAddGroup.eq).1 h2.symm
    rwa [neg_add_eq_sub] at this
  have hP0 : dn T a b β y₀ y₀' ≠ 0 := by
    intro h0
    obtain ⟨s, u, rd, rp, hsL, hsk, -, -, hl, hl'⟩ := spec V₀ z₀ z₀' hV₀ hV₀'
    have hz := ThetaCubePeriodicity.zero hT hL s hsL hsk ha hb hβ y₀ y₀' h0
    exact hne ((ThetaDoubleShift.shift2 hT a b β _ _ z₀ z₀' hl hl').1.2 hz)
  have hg := ThetaCubeValues.mem hp hU hT hL (up x hx) (up x' hx') ha hb hβ hn hd y₀ y₀' hP0
  have hfl : T.fl y₀ ≤ C.ptF (k0 K k Ω) P := (hπ P y₀ hy).1
  have hfl' : T.fl y₀' ≤ C.ptF (k0 K k Ω) P := (hπ' P y₀' hy').1
  have hk : C.ptF (k0 K k Ω) P ≤ C.ptF L P := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro c (hc | ⟨f, hfk, hfP, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (hkL hc))
    · exact IntermediateField.subset_adjoin _ _
        (Or.inr ⟨f, FL_le_FL_of_le₂ C hkL hfk, hfP, rfl⟩)
  have hpt : L ⊔ T.fl y₀ ⊔ T.fl y₀' ≤ C.ptF L P :=
    sup_le (sup_le (fun c hc => IntermediateField.subset_adjoin _ _ (Or.inl hc)) (hfl.trans hk))
      (hfl'.trans hk)
  have hGvP := (hGv p K k Ω hp hU C hC L).2 P
  obtain ⟨φ, ⟨hφL, hφv⟩, -⟩ := (hGvP.2.1 hP _ (hpt hg)).1
  have hφP : φ ∈ P.1 := hGvP.1.1 hP φ hφL
  refine ⟨φ, fun V y y' hV hV' hdy => ?_⟩
  obtain ⟨s, u, rd, rp, hsL, hsk, hR, hrp, hl, hl'⟩ := spec V y y' hV hV'
  obtain ⟨e1, e2⟩ := ThetaDoubleShift.shift2 hT a b β _ _ y y' hl hl'
  have hd' : dn T a b β (T.red s y₀) (T.red s y₀') ≠ 0 := fun h0 => hdy (e1.2 h0)
  have hTo := ThetaCubePeriodicity.red_to hT hL s hsL hsk (up x hx) (up x' hx') ha hb hβ hn hd y₀ y₀' hP0 hd'
  have huniq : ∀ {a b c : Ω}, s.SpecializesTo₂ a b → s.SpecializesTo₂ a c → b = c :=
    fun ⟨_, e1⟩ ⟨_, e2⟩ => e1.symm.trans e2
  have hj := (hJ8L p K k Ω hp hU C hC s u rd rp hsk hR).2.2 L hL hsL φ hφL P
  rw [← hφv] at hTo
  have hmem : φ ∈ (rp P).1 := hj.1.2 ⟨hφP, hTo.1⟩
  have hTo2 := hj.2 hmem
  rw [hrp] at hmem hTo2
  refine ⟨hmem, ?_⟩
  rw [huniq hTo2 hTo, e2]

end ThetaCubeFunction

end PadicSections.G.Mv
