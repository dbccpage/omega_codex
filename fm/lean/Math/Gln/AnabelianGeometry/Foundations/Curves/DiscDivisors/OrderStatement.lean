import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r r' d : ℕ} {Ω κ F' : Type} [Field Ω] [Field κ] [Field F'] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r' (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
def IsOffDiscDenominatorDivisor (X' : ModelInDiscsAtInfinity M' τ' C) (t : Fin (d + 1) → K) (Δ : HDiv Ω F') : Prop := (∀ Q, IsPlaceInDisc X' Q → Δ Q = 0) ∧
  ∀ Q, ¬ IsPlaceInDisc X' Q → IsLeast {o | ∃ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E ∧ (∀ i, X'.ex s * t i ∈ C.A) ∧ E Q = o} (-Δ Q)
def IsOnDiscUnitDivisor (X' : ModelInDiscsAtInfinity M' τ' C) (u : K) (ν : Fin (r' + 1) → ℤ) (Δ : HDiv Ω F') : Prop := (∀ Q, ¬ IsPlaceInDisc X' Q → Δ Q = 0) ∧
  ∃ (N : ℕ) (z : Fin (r' + 1) → Fin N → Ω), (∀ j i, ‖b.j (z j i)‖ < 1) ∧ u * ∏ j, ∏ i, C.pt j (b.j (z j i)) = mo C ν ∧
    ∀ j (z' : Ω), ‖b.j z'‖ < 1 → Δ (X'.Q j z') = (if z' = 0 then ν j else 0) - ∑ i, ((if z j i = z' then 1 else 0) - (if z' = 0 then 1 else 0))
end
def OffDiscDivisorExists : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (d : ℕ) (k' : FinitePadicSubfield l) (t : Fin (d + 1) → S'.K) u ν, IsLineDatum S'.C k'.1 ρ t u ν →
  ∃ Δ : HDiv Ω F', IsOffDiscDenominatorDivisor X' t Δ ∧ ∀ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E → ((∀ i, X'.ex s * t i ∈ S'.C.A) ↔ ∀ Q, ¬ IsPlaceInDisc X' Q → 0 ≤ E Q + Δ Q)
def OnDiscDivisorExists : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (d : ℕ) (k' : FinitePadicSubfield l) (t : Fin (d + 1) → S'.K) u ν, IsLineDatum S'.C k'.1 ρ t u ν →
  ∃ Δ : HDiv Ω F', IsOnDiscUnitDivisor X' u ν Δ ∧ ∀ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E →
    (∀ n : ℕ, (X'.ex s * u * mo S'.C (fun _ => (n : ℤ)) ∈ S'.C.B ↔ ∀ Q, IsPlaceInDisc X' Q → 0 ≤ (E + Δ + n • D0 X') Q)) ∧
    ∀ j o, HasOrderAt₄ S'.C (X'.ex s * u) j o → (E + Δ) (X'.Q j 0) = o
def DeX : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (d : ℕ) (k' : FinitePadicSubfield l) (t : Fin (d + 1) → S'.K) u ν, IsLineDatum S'.C k'.1 ρ t u ν →
  ∃ Δ₁ Δ₂ : HDiv Ω F', IsOffDiscDenominatorDivisor X' t Δ₁ ∧ IsOnDiscUnitDivisor X' u ν Δ₂ ∧ LineDatumHasDivisor X' t u (Δ₁ + Δ₂)
theorem DeX_of (hJ : OffDiscDivisorExists) (hB : OnDiscDivisorExists) : DeX := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t u ν hL
  obtain ⟨Δ₁, hd1, h1⟩ := hJ l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t u ν hL
  obtain ⟨Δ₂, hd2, h2⟩ := hB l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t u ν hL
  have h1z := hd1.1
  have h2z := hd2.1
  have hD0 : ∀ Q, ¬ IsPlaceInDisc X' Q → D0 X' Q = 0 := by
    intro Q hQ
    unfold D0
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hQ ⟨j, 0, by simp, rfl⟩
  refine ⟨Δ₁, Δ₂, hd1, hd2, fun s E hE => ⟨fun n => ?_, fun j o ho => ?_⟩⟩
  · show ((∀ i, X'.ex s * t i ∈ S'.C.A) ∧ X'.ex s * u * mo S'.C (fun _ => (n : ℤ)) ∈ S'.C.B) ↔ _
    rw [h1 s E hE, (h2 s E hE).1 n, Finsupp.le_def]
    constructor
    · rintro ⟨ha, hb⟩ Q
      by_cases hQ : IsPlaceInDisc X' Q
      · have := hb Q hQ
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
        rw [h1z Q hQ]; linarith
      · have := ha Q hQ
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
        rw [h2z Q hQ, hD0 Q hQ]; simp; linarith
    · intro h
      refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
      · have := h Q
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at this
        rw [h2z Q hQ, hD0 Q hQ] at this; simp at this; linarith
      · have := h Q
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
        rw [h1z Q hQ] at this; linarith
  · have := (h2 s E hE).2 j o ho
    have hz : Δ₁ (X'.Q j 0) = 0 := h1z _ ⟨j, 0, by simp, rfl⟩
    simp only [Finsupp.coe_add, Pi.add_apply] at this ⊢
    rw [hz]; linarith
theorem de_of_deX (h : DeX) : TwoVariableSeriesStatementOne := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t u ν hL
  obtain ⟨Δ₁, Δ₂, -, -, hD⟩ := h l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t u ν hL
  exact ⟨Δ₁ + Δ₂, hD⟩
end PadicSections.G.LocalCurveModels.Q
