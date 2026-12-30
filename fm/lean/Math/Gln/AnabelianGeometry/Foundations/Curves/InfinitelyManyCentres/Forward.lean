import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfinitelyManyCentres.ConstantValue

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def SeparatesDiagonalCentre : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (s₀ : Sp Ω), S.SpecializesIntoBaseField (k0 K k Ω) x s₀ →
    ({V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2} ∩ {V | V.1 ≠ V.2}).Finite →
  ∀ (s t : Sp Ω) (V V₁ V₂ : C.CurvePlace₂), S.SpecializationExtends (k0 K k Ω) x s s₀ → S.SpecializationExtends (k0 K k Ω) x t s₀ →
    PlaceSpecializesTo C (k0 K k Ω) t S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) t S.P₂ V → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V₁ → PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V₂ → V₁ = V₂

theorem diagonalCentreAtTorsionPoint_of_separates (hT6 : T6) (hSep : SeparatesDiagonalCentre) : DiagonalCentreAtTorsionPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hFi x s₀ hP hinf
  have hC0 : C.IsCurveModel := hC'.1
  have h6 := hT6 p K k Ω hp hU h T hT' C C S hS' (fq_of_find_of_eq_neg S.π₁ S.π₂ hπ hFi) hO x
  have hup₀ : S.Up (k0 K k Ω) x s₀ := hP.1
  have hlab : ∀ s, S.SpecializationExtends (k0 K k Ω) x s s₀ → T.red s (S.rep x) - T.red s₀ (S.rep x) ∈ T.Λ :=
    fun s hab => h6.2.2.2.1 s s₀ hup₀ hab
  have hG2 : G2 C C (k0 K k Ω) S.P₁ S.P₂ := hS'.2.2.2.2.2.1
  have hkL : (k0 K k Ω) ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hG1 : C.IsGenericPointOver (k0 K k Ω) S.P₁ := by
    have hreg := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) S.P₂)).2 S.P₁).1.1 hG2.2
    exact ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 S.P₁).1.2 fun f hf => hreg f (FL_le_FL_of_le C hkL hf)
  set y₁ : T.M := Quotient.out (S.π₁ S.P₁) with hy₁d
  set y₂ : T.M := Quotient.out (S.π₂ S.P₂) with hy₂d
  have hy₁ : S.π₁ S.P₁ = ZarhinThetaJacobians.cl T y₁ := (QuotientAddGroup.out_eq' _).symm
  have hy₂ : S.π₂ S.P₂ = ZarhinThetaJacobians.cl T y₂ := (QuotientAddGroup.out_eq' _).symm
  have hX : S.m • (S.rep x) - (y₁ + y₂) ∈ T.Λ := by
    rw [← PadicSections.G.PointFieldHomFixed.cl_eq_iff]
    have e0 : ZarhinThetaJacobians.cl T (S.rep x) = x.1 := QuotientAddGroup.out_eq' _
    have := x.2
    rw [← e0] at this
    rw [show ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ from rfl, ← hy₁, ← hy₂, ← this]
    rfl
  set y₀ : ZarhinThetaJacobians.ThetaQuotientGroup T := ZarhinThetaJacobians.cl T (S.m • T.red s₀ (S.rep x)) with hy₀d
  have hsub : {V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2} ⊆ {V | S.π₁ V.1 + S.π₂ V.2 = y₀} := by
    rintro ⟨V₁, V₂⟩ ⟨s, hab, h1, h2⟩
    have hs : s.IsSpecializationOver (k0 K k Ω) := hab.1.1
    have e1 := morphism_specialization_eq_cl_red hp hU C hC0 T S.π₁ hS'.2.2.1 s hs S.P₁ V₁ hG1 h1 y₁ hy₁
    have e2 := morphism_specialization_eq_cl_red hp hU C hC0 T S.π₂ hS'.2.2.2.1 s hs S.P₂ V₂ hG2.1 h2 y₂ hy₂
    show S.π₁ V₁ + S.π₂ V₂ = y₀
    rw [e1, e2, hy₀d, show ZarhinThetaJacobians.cl T (T.red s y₁) + ZarhinThetaJacobians.cl T (T.red s y₂) = ZarhinThetaJacobians.cl T (T.red s y₁ + T.red s y₂) from rfl,
      PadicSections.G.PointFieldHomFixed.cl_eq_iff]
    have hr := (hT'.o8 s hs).1 _ hX
    have hl := T.Λ.nsmul_mem (hlab s hab) S.m
    have e : T.red s y₁ + T.red s y₂ - S.m • T.red s₀ (S.rep x) =
        S.m • (T.red s (S.rep x) - T.red s₀ (S.rep x)) - T.red s (S.m • (S.rep x) - (y₁ + y₂)) := by
      rw [map_sub, map_add, map_nsmul, smul_sub]; abel
    rw [e]
    exact T.Λ.sub_mem hl hr
  have hoff : ({V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2} ∩ {V | V.1 ≠ V.2}).Finite :=
    (hFi 1 one_ne_zero y₀).subset fun V ⟨hV, hne⟩ => ⟨hne, by simpa using hsub hV⟩
  obtain ⟨⟨V, V'⟩, ⟨t, habt, ht1, ht2⟩, hVV⟩ : ∃ V ∈ {V : C.CurvePlace₂ × C.CurvePlace₂ | ∃ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V.1 ∧ PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V.2}, V.1 = V.2 := by
    by_contra hno
    push Not at hno
    exact hinf (hoff.subset fun V hV => ⟨hV, hno V hV⟩)
  simp only at hVV
  subst hVV
  have htO : t.IsSpecializationOver (k0 K k Ω) := habt.1.1
  refine ⟨T.red t (S.rep x), red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x t V htO ht1 ht2, fun s hab => ?_⟩
  have hs : s.IsSpecializationOver (k0 K k Ω) := hab.1.1
  obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC0 s hs
  have h1 := ct_of_reduction_eq C _ s u rd rp hR S.P₁ (rp S.P₁) rfl
  have h2 := ct_of_reduction_eq C _ s u rd rp hR S.P₂ (rp S.P₂) rfl
  have heq := hSep p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hFi x s₀ hP hoff s t V
    (rp S.P₁) (rp S.P₂) hab habt ht1 ht2 h1 h2
  refine ⟨rp S.P₁, hs, h1, heq ▸ h2, ?_⟩
  have e : T.red s (S.rep x) - T.red t (S.rep x) = (T.red s (S.rep x) - T.red s₀ (S.rep x)) - (T.red t (S.rep x) - T.red s₀ (S.rep x)) := by abel
  rw [e]
  exact T.Λ.sub_mem (hlab s hab) (hlab t habt)

end PadicSections.G
