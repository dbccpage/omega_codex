import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CartierDiagonalOrder : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M) (s₀ s₁ : Sp Ω), x₀ ∈ T.TorsionPreimageSubgroup S.m →
    S.SpecializesIntoBaseField (k0 K k Ω) x s₀ → (∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ↔ ∃ V : C.CurvePlace₂, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀) →
    S.Dvx (k0 K k Ω) x s₁ x₀ →
    ∀ φ ∈ S.om (k0 K k Ω) x, ∃ b ∈ S.IntegralElementsAt (k0 K k Ω) x, s₀.SpecializesTo₂ b 1 ∧ ∃ χ ∈ S.om (k0 K k Ω) x,
      S.C1 p (k0 K k Ω) x χ (b * φ) ∧
      ∀ j : ℕ, φ / S.δ S.Δ₁.t₀ ^ j ∈ s₁.w → χ / S.δ S.Δ₁.t₀ ^ (p * (j + 1) - 1) ∈ s₁.w

def NoPoleAtDiagonal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M) (s₀ s₁ : Sp Ω), x₀ ∈ T.TorsionPreimageSubgroup S.m →
    S.SpecializesIntoBaseField (k0 K k Ω) x s₀ → (∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ↔ ∃ V : C.CurvePlace₂, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀) →
    S.Dvx (k0 K k Ω) x s₁ x₀ →
    ∀ φ ∈ S.om (k0 K k Ω) x, φ ∈ s₁.w

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂)

theorem mul_mem_bx (L0 : IntermediateField K Ω) (x : S.X) {a b : Ω} (ha : a ∈ S.IntegralElementsAt L0 x)
    (hb : b ∈ S.IntegralElementsAt L0 x) : a * b ∈ S.IntegralElementsAt L0 x :=
  ⟨mul_mem ha.1 hb.1, ha.2.mul hb.2⟩

theorem pow_mem_bx (L0 : IntermediateField K Ω) (x : S.X) {a : Ω} (ha : a ∈ S.IntegralElementsAt L0 x)
    (n : ℕ) : a ^ n ∈ S.IntegralElementsAt L0 x :=
  ⟨pow_mem ha.1 n, ha.2.pow n⟩

theorem c1_smul (p : ℕ) (L0 : IntermediateField K Ω) (x : S.X) {χ ψ c : Ω}
    (h : S.C1 p L0 x χ ψ) (hc : c ∈ S.E L0 x) : S.C1 p L0 x (c ^ p * χ) (c * ψ) := by
  obtain ⟨a, ha, h1, h2⟩ := h
  refine ⟨fun i j => c * a i j, fun i j => mul_mem hc (ha i j), ?_, by rw [h2]⟩
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

theorem specialization_mul_one {Ω : Type} [Field Ω] (s : Sp Ω) {a b : Ω} (ha : s.SpecializesTo₂ a 1) (hb : s.SpecializesTo₂ b 1) :
    s.SpecializesTo₂ (a * b) 1 := by
  obtain ⟨ha', ha1⟩ := ha
  obtain ⟨hb', hb1⟩ := hb
  refine ⟨mul_mem ha' hb', ?_⟩
  have : (⟨a * b, mul_mem ha' hb'⟩ : s.w) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
  rw [this, map_mul, ha1, hb1, mul_one]

theorem div_pow_mem_of_le {Ω : Type} [Field Ω] (w : ValuationSubring Ω) {δ y : Ω} (hδ : δ ∈ w)
    (hδ0 : δ ≠ 0) {a b : ℕ} (hab : a ≤ b) (hy : y / δ ^ b ∈ w) : y / δ ^ a ∈ w := by
  have : y / δ ^ a = y / δ ^ b * δ ^ (b - a) := by
    have hb : δ ^ b = δ ^ a * δ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [hb]
    field_simp
  rw [this]
  exact mul_mem hy (pow_mem hδ _)

end PadicSections.G.Mv
