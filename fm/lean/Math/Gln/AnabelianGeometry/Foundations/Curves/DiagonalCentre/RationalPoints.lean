import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.LeadingTerms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem red_comp_sub_red_mem_lattice {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT' : T.IsThetaVariety p k h) (hPs : ThetaFunctionFourthStatement) (s s₃ : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) (hs3 : s₃.IsSpecializationOver (k0 K k Ω)) (Y : T.M)
    (n : ℕ) (hn : ¬ p ∣ n) (hY : T.red s Y ∈ T.TorsionPreimageSubgroup n) :
    T.red (SpecializationComposition.comp s s₃) Y - T.red s Y ∈ T.Λ := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  set W : T.M := T.red s Y with hW
  have hu := reduction_sub_mem_lattice_of_values_extra_points hp hU hT' hPs (SpecializationComposition.comp s s₃) (SpecializationComposition.specializationOver_comp hs hs3) Y
    (T.red s₃ W) {W} (by
      intro n B hB hsum hDX hDZ hDF f hf
      have hRg := hf B hB hsum
      exact SpecializationComposition.to_comp (hRg.2 s Y hs (hDF W (Finset.mem_singleton_self W)))
        (hRg.2 s₃ W hs3 hDZ))
  have hfl := PadicSections.G.PointFieldGenericSum.tors_le hT' hn hY (k0 K k Ω) hk0.1
  have hfix := PadicSections.G.ReductionFixedConstant.red_fix hT' hk0 _ hfl s₃ hs3
  rw [PadicSections.G.PointFieldHomFixed.cl_eq_iff] at hfix
  have e : T.red (SpecializationComposition.comp s s₃) Y - W =
      (T.red (SpecializationComposition.comp s s₃) Y - T.red s₃ W) + (T.red s₃ W - W) := by abel
  rw [e]
  exact T.Λ.add_mem hu hfix

def ClassDifferenceAtRationalPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (V : C.CurvePlace₂) (s s' : Sp Ω), C.IsRationalPointOver (k0 K k Ω) V → s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → s'.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s' S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s' S.P₂ V →
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) ∧
      T.red s' (S.rep x) - T.red s (S.rep x) - (σ • (S.rep x) - (S.rep x)) ∈ T.Λ

theorem diagonalCentreClassDifference_of_rationalPoint (hPs : ThetaFunctionFourthStatement) (h0 : ClassDifferenceAtRationalPoint) : DiagonalCentreClassDifference := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x V s s' hs h1 h2 hs' h1' h2'
  by_cases hV : C.IsRationalPointOver (k0 K k Ω) V
  · exact h0 p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x V s s' hV hs h1 h2 hs' h1' h2'
  have hC0 : C.IsCurveModel := hC'.1
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hG : C.IsGenericPointOver (k0 K k Ω) V := by
    by_contra hng
    apply hV
    refine (placeDivisorSecondStatement_holds p K k Ω hp hU C hC0 _ V).2 fun f hf hfV => ?_
    have ha := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 V).2.2.1 hng _
      (placeValue_mem_ptF C _ V f (Subfield.subset_closure (Or.inl hf)) hfV)
    exact PadicSections.G.BaseAlgebraicClosureImage.mem_of_int _ hk0.1 ha.isIntegral
  have hregV : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ V.1 := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 V).1.1 hG
  have hinf : C.IsRationalPointOver (k0 K k Ω) C.inf :=
    RationalSupport.pt_mono ⊥ _ bot_le (placeDivisorSecondStatement_holds p K k Ω hp hU C hC0) _ hC0.2.2.2.2.2.2.2.1
  obtain ⟨s₃, hext, hrp⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C hC0 (k0 K k Ω) V le_rfl hG).1
    (TrivialSpecialization Ω) C.inf (trivialSpecialization_ov _)
  have hs3 : s₃.IsSpecializationOver (k0 K k Ω) := fun c hc => hext c hc c (trivialSpecialization_to c)
  obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC0 s₃ hs3
  have hCt3 : PlaceSpecializesTo C (k0 K k Ω) s₃ V C.inf := ct_of_reduction_eq C _ s₃ u rd rp hR _ _ (hrp u rd rp hR)
  have hct : ∀ (t : Sp Ω) (P : C.CurvePlace₂), PlaceSpecializesTo C (k0 K k Ω) t P V → PlaceSpecializesTo C (k0 K k Ω) (SpecializationComposition.comp t s₃) P C.inf :=
    fun t P ht f hf hfV => SpecializationComposition.to_comp (ht f hf (hregV f hf)) (hCt3 f hf hfV)
  obtain ⟨σ, hσ, hx⟩ := h0 p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x C.inf
    (SpecializationComposition.comp s s₃) (SpecializationComposition.comp s' s₃) hinf (SpecializationComposition.specializationOver_comp hs hs3) (hct s _ h1) (hct s _ h2)
    (SpecializationComposition.specializationOver_comp hs' hs3) (hct s' _ h1') (hct s' _ h2')
  have hm : ¬ p ∣ S.m := hS'.2.2.2.2.1
  have hc := red_comp_sub_red_mem_lattice hp hU hT' hPs s s₃ hs hs3 (S.rep x) S.m hm (red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s V hs h1 h2)
  have hc' := red_comp_sub_red_mem_lattice hp hU hT' hPs s' s₃ hs' hs3 (S.rep x) S.m hm
    (red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s' V hs' h1' h2')
  refine ⟨σ, hσ, ?_⟩
  have e : T.red s' (S.rep x) - T.red s (S.rep x) - (σ • (S.rep x) - (S.rep x)) =
      (T.red (SpecializationComposition.comp s' s₃) (S.rep x) - T.red (SpecializationComposition.comp s s₃) (S.rep x) - (σ • (S.rep x) - (S.rep x)))
      - (T.red (SpecializationComposition.comp s' s₃) (S.rep x) - T.red s' (S.rep x))
      + (T.red (SpecializationComposition.comp s s₃) (S.rep x) - T.red s (S.rep x)) := by abel
  rw [e]
  exact T.Λ.add_mem (T.Λ.sub_mem hx hc') hc

end PadicSections.G
