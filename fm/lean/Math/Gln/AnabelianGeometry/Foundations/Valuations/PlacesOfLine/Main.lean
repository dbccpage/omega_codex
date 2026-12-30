import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.PowerQuotientValues
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.Characteristic
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ArithmeticStepAssembly
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.ChebotarevWeilReciprocity
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.AlgebraicIdentity

noncomputable section

namespace PadicSections
namespace G
namespace WeilReciprocityCoreAssembly

open HE LineArithmeticStep ConstantsPolynomialPullback PolynomialPullbackValues PlacesSameRestriction PlacesOverInfinityValues IntegralVariableConstantValue PowerQuotientConstantValues Polynomial

theorem cOneLPart_symm {l : ℕ} {E : Type} [Field E] {z z' : E} (h : COneLPart l z z') :
    COneLPart l z' z := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, by rw [← inv_div, inv_pow, h, inv_one]⟩

theorem cMap_zero {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) :
    cMapE1 p D e1 0 = 0 := by
  simp [cMapE1]

theorem chebotarevWeilReciprocityCore_of (hMa : SplitMonicPairOfChebotarev) : ChebotarevWeilReciprocityCore := by
  intro hCh p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo N hN E hEf hE
    q₀ q₁ hne
  have hchar : CharP D.Om p := ClosureCharP.charP (ka := ka) D hR hKo
  have he : IsConstantFieldEmbedding p D e1 := hCo.1
  have hOm : OmAx l D := hR.2.1
  have hnt : ∀ q : ActivePlaces p l D e1 t m, q.1.2.2 ≠ ⊤ := fun q => by
    obtain ⟨x, hx1, hxI, -⟩ := q.2.2
    exact ne_top_of_inert p _ x hx1 hxI
  have hcls : ∀ q : ActivePlaces p l D e1 t m,
      (∃ c ∈ kA p, q.1.2.2.valuation (cX p - c) < 1) ∨ cX p ∉ q.1.2.2 := fun q => by
    by_cases h : cX p ∈ q.1.2.2
    · exact Or.inl (xval p _ (hnt q) h)
    · exact Or.inr h
  have key : ∀ (w₀ : RatFuncZModClosure p) (w₁ : Option (RatFuncZModClosure p)), HasSplitMonicPair p l (constantFieldImage p D he) N E w₀ w₁ →
      ∃ (P Q : Polynomial D.Om) (m' : ℕ), m ≤ m' ∧
        (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) ∧
        P.eval t ≠ 0 ∧ Q.eval t ≠ 0 ∧ P.eval t / Q.eval t ∈ D.Omm m' ∧
        (∀ q : ActivePlaces p l D e1 t m, ∃ c, CValAt p D e1 q.1.2.2 P Q c) ∧
        ∃ g g' : Polynomial (RatFuncZModClosure p),
          ¬ COneLPart l (hv p g g' w₀) ((w₁.map (hv p g g')).getD 1) ∧
          (∀ q : ActivePlaces p l D e1 t m, ∀ c c', c ∈ kA p → q.1.2.2.valuation (cX p - c) < 1 →
            CValAt p D e1 q.1.2.2 P Q c' → c' = hv p g g' c) ∧
          (∀ q : ActivePlaces p l D e1 t m, ∀ c', cX p ∉ q.1.2.2 → CValAt p D e1 q.1.2.2 P Q c' → c' = 1) := by
    rintro w₀ w₁ ⟨g, g', hm, hm', -, -, hco, hroots, -, -, -, hlp⟩
    have hgk : ∀ n, g.coeff n ∈ kA p := fun n => kP_subset_kA p D he (hco n).1
    have hgk' : ∀ n, g'.coeff n ∈ kA p := fun n => kP_subset_kA p D he (hco n).2
    obtain ⟨G, hG⟩ := pull p D he fun n => (hco n).1
    obtain ⟨G', hG'⟩ := pull p D he fun n => (hco n).2
    set P := (G ^ g'.natDegree).map (kO p D).subtype with hPdef
    set Q := (G' ^ g.natDegree).map (kO p D).subtype with hQdef
    have hP : cMapE1 p D e1 P = g ^ g'.natDegree := by
      rw [hPdef, cMap_map p D he, Polynomial.map_pow, hG]
    have hQ : cMapE1 p D e1 Q = g' ^ g.natDegree := by
      rw [hQdef, cMap_map p D he, Polynomial.map_pow, hG']
    have hPc : ∀ n, P.coeff n ∈ algebraicConstants p D := fun n => by rw [hPdef, coeff_map]; exact Subtype.property _
    have hQc : ∀ n, Q.coeff n ∈ algebraicConstants p D := fun n => by rw [hQdef, coeff_map]; exact Subtype.property _
    have hP0 : P ≠ 0 := by
      intro h
      have := congrArg (cMapE1 p D e1) h
      rw [hP, cMap_zero] at this
      exact (hm.pow _).ne_zero this
    have hQ0 : Q ≠ 0 := by
      intro h
      have := congrArg (cMapE1 p D e1) h
      rw [hQ, cMap_zero] at this
      exact (hm'.pow _).ne_zero this
    have hoff : ∀ q : ActivePlaces p l D e1 t m, ∀ c ∈ kA p, q.1.2.2.valuation (cX p - c) < 1 →
        g.eval c ≠ 0 ∧ g'.eval c ≠ 0 := by
      intro q c hc hv
      have h : (g * g').eval c ≠ 0 := by
        intro h0
        obtain ⟨hnE, hDw⟩ := hroots c h0 q.1.2.2 hv
        exact hnE (hE q hDw)
      rw [eval_mul] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    obtain ⟨m', hmm, hOmm⟩ := exists_eval_div_eval_mem_Omm l D hOm htm P Q
    refine ⟨P, Q, m', hmm, fun n => ⟨hPc n, hQc n⟩, ConstantsPolynomialPullback.eval_ne p D hP0 hPc htk,
      ConstantsPolynomialPullback.eval_ne p D hQ0 hQc htk, hOmm, ?_, g, g', hlp, ?_, ?_⟩
    · intro q
      rcases hcls q with ⟨c, hc, hv⟩ | hX
      · exact ⟨_, valAt_fin p D _ hc hv hgk hgk' (hoff q c hc hv).1 (hoff q c hc hv).2 hP hQ⟩
      · exact ⟨1, valAt_inf p D _ hX hm hm' hgk hgk' hP hQ⟩
    · intro q c c' hc hv hc'
      have h1 := valAt_fin p D _ hc hv hgk hgk' (hoff q c hc hv).1 (hoff q c hc hv).2 hP hQ
      exact val_uniq p _ hc'.1 h1.1 hc'.2.2 h1.2.2
    · intro q c' hX hc'
      have h1 := valAt_inf p D _ hX hm hm' hgk hgk' hP hQ
      exact val_uniq p _ hc'.1 h1.1 hc'.2.2 h1.2.2
  have hMa' := hMa hCh p l hl hpl (constantFieldImage p D he) (kP_subset_kA p D he) (exists_isPrimitiveRoot_mem_kP p l D he hl hpl hOm) N hN E hEf
  rcases hcls q₀ with ⟨c0, hc0, hv0⟩ | hX0 <;> rcases hcls q₁ with ⟨c1, hc1, hv1⟩ | hX1
  · have hnc : ¬ Conj p (constantFieldImage p D he) c0 c1 := fun hcj =>
      hne (same_conj p D he _ _ hc0 hc1 hv0 hv1 hcj)
    obtain ⟨P, Q, m', hm', hco, hPt, hQt, hOmm, hval, g, g', hlp, hfin, -⟩ :=
      key c0 (some c1) (hMa' c0 hc0 (some c1) (by rintro w ⟨⟩; exact ⟨hc1, hnc⟩))
    refine ⟨P, Q, m', hm', hco, hPt, hQt, hOmm, hval, fun c₀ c₁ h₀ h₁ => ?_⟩
    rw [hfin q₀ c0 c₀ hc0 hv0 h₀, hfin q₁ c1 c₁ hc1 hv1 h₁]
    simpa using hlp
  · obtain ⟨P, Q, m', hm', hco, hPt, hQt, hOmm, hval, g, g', hlp, hfin, hinf⟩ :=
      key c0 none (hMa' c0 hc0 none (by rintro w ⟨⟩))
    refine ⟨P, Q, m', hm', hco, hPt, hQt, hOmm, hval, fun c₀ c₁ h₀ h₁ => ?_⟩
    rw [hfin q₀ c0 c₀ hc0 hv0 h₀, hinf q₁ c₁ hX1 h₁]
    simpa using hlp
  · obtain ⟨P, Q, m', hm', hco, hPt, hQt, hOmm, hval, g, g', hlp, hfin, hinf⟩ :=
      key c1 none (hMa' c1 hc1 none (by rintro w ⟨⟩))
    refine ⟨P, Q, m', hm', hco, hPt, hQt, hOmm, hval, fun c₀ c₁ h₀ h₁ => ?_⟩
    rw [hinf q₀ c₀ hX0 h₀, hfin q₁ c1 c₁ hc1 hv1 h₁]
    intro h
    exact hlp (by simpa using cOneLPart_symm h)
  · exact absurd (same_inf p D he _ _ hX0 hX1) hne

theorem chebotarevWeilReciprocityCore_of_cheb (hC : ChebotarevFiniteFieldSplit.ChebotarevTwoPoints) : ChebotarevWeilReciprocityCore :=
  chebotarevWeilReciprocityCore_of (SplitMonicPairAssembly.splitMonicPairOfChebotarev_of hC FiniteFieldIdentityProof.finiteFieldSymbolIdentity_holds)

end WeilReciprocityCoreAssembly
end G
end PadicSections
