import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.Descent
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericValuesInjective

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CoordinateParameterAtGenericPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (P : C.CurvePlace₂),
    C.IsGenericPointOver (k0 K k Ω) P → IsEtaleParameter C (k0 K k Ω) P Δ.t₀

theorem noPoleAtDiagonal_of_coordinateParameter (hEt : CoordinateParameterAtGenericPoint) : NoPoleAtDiagonal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x x₀ s₀ s₁ hx₀ hPn hiff hDv φ hφ
  have hAt := hDv.2
  have hUp := ((hiff s₁).2 ⟨S.P₂, hAt⟩).1
  have hE : IsEtaleParameter C (k0 K k Ω) S.P₂ S.Δ₁.t₀ := hEt p K k Ω hp hU C hC.1 S.Δ₁ S.P₂ hS.2.2.2.2.2.1.1
  have hE2 : IsEtaleParameter C (k0 K k Ω) S.P₂ S.Δ₂.t₀ := hΔ ▸ hE
  have h1 := hφ.2 s₁ S.P₂ S.P₂ S.Δ₁.t₀ S.Δ₂.t₀ hAt.1 hUp.2 hAt.2.1 hAt.2.2.1 hE hE2
  have e : ∀ V : C.CurvePlace₂, C.vl V (1 : C.F) = 1 := fun V => by
    simpa using PadicSections.G.value_algebraMap₂ C V 1
  rw [S.Δ₁.h₁, S.Δ₂.h₁, e, e, mul_one, div_one] at h1
  exact h1

end PadicSections.G.Mv
