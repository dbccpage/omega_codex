import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CorrespondencePairPremises (Q : ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (C : Cv K Ω) (Δ : CoordinateDerivation₂ C) (C' : Cv K Ω) (Δ' : CoordinateDerivation₂ C')
    (_P : C'.CurvePlace₂) (G : Type) [Group G] [Fintype G] (_ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (_ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)) (_ε : G → ℤ), Prop) : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  C.IsCurveModelWithThetaCharacteristic → Jac →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε → Q p K k Ω C Δ C' Δ' P G ρ ρ' ε

def CorrespondenceClassRepresentative : Prop :=
  CorrespondencePairPremises fun _p _K k _Ω _ _ _ _ _ _ _ C _Δ _C' _Δ' P _G _ _ ρ ρ' ε =>
    ∀ X : C.Dv, Cor k C P ρ ρ' ε X → ∃ X' : C.Dv, Cor k C P ρ ρ' ε X' ∧ IsPointFieldDegreeZeroDivisor k C P X'

def CorrespondenceHeightDescent : Prop :=
  CorrespondencePairPremises fun p _K k _Ω _ _ _ _ _ _ _ C Δ _C' Δ' P _G _ _ ρ ρ' ε =>
    ∃ q : C.Dv → ℕ, ∀ X : C.Dv, Cor k C P ρ ρ' ε X → IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X 0 →
      IsBackwardDifferentialMap k p Δ Δ' P X 0 → ∃ Y : C.Dv, Cor k C P ρ ρ' ε Y ∧ IsPointFieldDegreeZeroDivisor k C P Y ∧ q Y < q X

theorem divisorPair_of_representative_of_descent (hSrA : SrA) (hSrB : SrB) (hr : CorrespondenceClassRepresentative) (hd : CorrespondenceHeightDescent) :
    Pair := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hM hJ G _ _ ρ ρ' ε hG hρ hρ' hOd X hX
  obtain ⟨X₁, hX₁, hG₁⟩ := hr p K k Ω hp hU C hC Δ C' hC' Δ' P hP hM hJ G ρ ρ' ε hG hρ hρ' hOd X hX
  obtain ⟨q, hq⟩ := hd p K k Ω hp hU C hC Δ C' hC' Δ' P hP hM hJ G ρ ρ' ε hG hρ hρ' hOd
  have hex : ∃ n : ℕ, ∃ Y : C.Dv, Cor k C P ρ ρ' ε Y ∧ IsPointFieldDegreeZeroDivisor k C P Y ∧ q Y = n := ⟨_, X₁, hX₁, hG₁, rfl⟩
  obtain ⟨Y, hY, hGY, hqY⟩ := Nat.find_spec hex
  obtain ⟨A, hA, -⟩ := hSrA p K k Ω hp hU C hC Δ C' hC' Δ' P hP Y hGY
  obtain ⟨B, hB, -⟩ := hSrB p K k Ω hp hU C hC Δ C' hC' Δ' P hP Y hGY
  refine ⟨Y, A, B, hY, hGY, hA, hB, ?_⟩
  by_contra hAB
  push Not at hAB
  obtain ⟨rfl, rfl⟩ := hAB
  obtain ⟨Z, hZ, hGZ, hlt⟩ := hq Y hY hGY hA hB
  exact Nat.find_min hex (hqY ▸ hlt) ⟨Z, hZ, hGZ, rfl⟩

end PadicSections.G.Mv
