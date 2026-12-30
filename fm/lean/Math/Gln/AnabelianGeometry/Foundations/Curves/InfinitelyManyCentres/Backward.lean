import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfinitelyManyCentres.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.LeadingTermsBaseField

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ConstantValueAtDiagonalCentres : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M), x₀ ∈ T.TorsionPreimageSubgroup S.m → (∃ (s : Sp Ω) (V : C.CurvePlace₂), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ ∧ S.Up (k0 K k Ω) x s) →
    ∀ b ∈ S.IntegralElementsAt (k0 K k Ω) x, ∃ c : Ω, ∀ (s : Sp Ω) (V : C.CurvePlace₂), S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀ → s.SpecializesTo₂ b c

theorem diagonalCentrePointsLieAbove_of_constantValue (hC : ConstantValueAtDiagonalCentres) : DiagonalCentrePointsLieAbove := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hFi x s₀ hP hinf x₀ hx₀ hfw s V hA
  obtain ⟨⟨V₁, V₂⟩, s', hab, -, -⟩ := Set.Infinite.nonempty hinf
  obtain ⟨V', hA'⟩ := hfw s' hab
  have hup' : S.Up (k0 K k Ω) x s' := hab.1
  have hcst := hC p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hFi x x₀ hx₀ ⟨s', V', hA', hup'⟩
  refine ⟨⟨hA.1, ?_⟩, fun b hb c hc => ?_⟩
  · have hl : T.red s (S.rep x) - T.red s' (S.rep x) ∈ T.Λ := by
      have := T.Λ.sub_mem hA.2.2.2 hA'.2.2.2
      simpa using this
    have e : T.red s (S.rep x) + S.b₀ = (T.red s' (S.rep x) + S.b₀) + (T.red s (S.rep x) - T.red s' (S.rep x)) := by abel
    rw [e, ThetaShiftCharacter.theta_shift T hT' _ _ hl]
    exact mul_ne_zero (mul_ne_zero (ThetaShiftCharacter.cx_ne_zero T _) (ThetaShiftCharacter.chi_ne T _ _)) hup'.2
  · obtain ⟨c', hc'⟩ := hcst b hb
    have e1 := SpecializationComposition.to_unique s' (hab.2 b hb c hc) (hc' s' V' hA')
    rw [e1]
    exact hc' s V hA

end PadicSections.G
