import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.FormWithPrescribedPoles

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def FrobeniusValues {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (p : ℕ)
    (ξ : C.CurvePlace₂ →₀ C.F) : C.CurvePlace₂ →₀ C.F :=
  Finsupp.onFinset ξ.support (fun V => if ξ V = 0 then 0 else ξ V ^ p) (by
    intro V h
    by_contra h'
    exact h (if_pos (Finsupp.notMem_support_iff.1 h')))

def PdQ1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ),
    ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (E₁ : IntermediateField K Ω) (X Y' : C.Dv), k0 K k Ω ≤ E₁ →
    X ∈ RationallySpannedDivisors C E₁ → X ∈ B.DegreeZeroDivisors Ω C.F → Y' ∈ B.DegreeZeroDivisors Ω C.F →
    eX ρ ε Y' - Fintype.card G • Y' ∈ B.Prin Ω C.F →
    ∀ ga : C.F, ga ≠ 0 → B.IsDivOf Ω C.F ga (p • Y' - X) →
    ∀ w₀ ∈ C.FunctionSubfieldOver E₁, Δ.dl ga - w₀ ∈ Δ.FormsWithBoundedPoles 0 →
      Fintype.card G • (Δ.dl ga - w₀) - Δ.eh ρ ε (Δ.dl ga - w₀) ∈ C.FunctionSubfieldOver E₁

def FixedFormsDualClasses : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ),
    ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → IsAdmissibleClassFunction p Δ ρ ε →
  ∀ T : Finset C.CurvePlace₂, ∃ (m : ℕ) (h : Fin m → C.F) (ξ : Fin m → C.CurvePlace₂ →₀ C.F) (f : Fin m → C.F),
    (∀ i, h i ∈ Δ.FormsWithBoundedPoles 0 ∧ h i ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ i, IsRationalRepartition k C (ξ i) ∧ ∀ V ∈ (ξ i).support, V ∉ T) ∧
    (∀ i j, Δ.pr (ξ i) (h j) = if i = j then 1 else 0) ∧
    (∀ i, ∀ w ∈ Δ.FormsWithBoundedPoles 0, Δ.eh ρ ε w = 0 → Δ.pr (ξ i) w = 0) ∧
    (∀ i, f i ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ IsCongruentModAdeles C 0 (FrobeniusValues p (ξ i) - ξ i) (f i)) ∧
    ∀ w ∈ Δ.FormsWithBoundedPoles 0, Δ.eh ρ ε w = Fintype.card G • w → w ∈ Submodule.span Ω (Set.range h)

def PdA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E₁ : IntermediateField K Ω) (X Y' : C.Dv), k0 K k Ω ≤ E₁ →
    X ∈ RationallySpannedDivisors C E₁ → X ∈ B.DegreeZeroDivisors Ω C.F →
    ∀ ga : C.F, ga ≠ 0 → B.IsDivOf Ω C.F ga (p • Y' - X) →
    ∀ (ξ : C.CurvePlace₂ →₀ C.F) (f : C.F), IsRationalRepartition k C ξ → (∀ V ∈ ξ.support, V ∉ X.support ∧ V ∉ Y'.support) →
      f ∈ C.FunctionSubfieldOver (k0 K k Ω) → IsCongruentModAdeles C 0 (FrobeniusValues p ξ - ξ) f →
      Δ.pr ξ (Δ.dl ga) ^ p - Δ.pr ξ (Δ.dl ga) ∈ E₁

def PdB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X Y' : C.Dv), X ∈ RationallySpannedDivisors C (C'.ptF (k0 K k Ω) P) → X ∈ B.DegreeZeroDivisors Ω C.F → IsBackwardDifferentialMap k p Δ Δ' P X 0 →
    ∀ ga : C.F, ga ≠ 0 → B.IsDivOf Ω C.F ga (p • Y' - X) →
    ∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ → Δ.pr ξ (Δ.dl ga) ∈ C'.ptF (k0 K k Ω) P

end PadicSections.G.Mv
