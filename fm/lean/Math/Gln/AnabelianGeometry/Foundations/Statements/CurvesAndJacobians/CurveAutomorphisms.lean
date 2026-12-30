import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.DerivationAtPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section R

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def ka {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) : B.ConstantPreservingAut₃ Ω C.F :=
  ⟨γ.toRingEquiv, fun c => ⟨c, γ.commutes c⟩, fun c => ⟨c, γ.symm.commutes c⟩⟩

variable (k) in
def RationalAutomorphisms (C : Cv K Ω) : Set (C.F ≃ₐ[Ω] C.F) :=
  {γ | ∀ f : C.F, f ∈ C.FunctionSubfieldOver (k0 K k Ω) ↔ γ f ∈ C.FunctionSubfieldOver (k0 K k Ω)}

def CoordinateDerivation₂.sh {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F) (h : C.F) : C.F :=
  γ h * Δ.dr (γ Δ.t₀)

def eX {C : Cv K Ω} {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ)
    (X : C.Dv) : C.Dv :=
  ∑ g : G, ε g • B.HDiv.push (ka (ρ g)) X

def CoordinateDerivation₂.eh {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ε : G → ℤ) (h : C.F) : C.F :=
  ∑ g : G, ε g • Δ.sh (ρ g) h

def IsAdmissibleClassFunction (p : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) : Prop :=
  (∀ g g' : G, ε (g * g') = ε (g' * g)) ∧ (∀ g : G, ε g⁻¹ = ε g) ∧
    (∀ g : G, ∑ g' : G, ε g' * ε (g'⁻¹ * g) = Fintype.card G * ε g) ∧
    ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.CartierOperator p (Δ.eh ρ ε h) = 0 → Δ.eh ρ ε h = 0

variable (k) in
def IsPointFieldDivisorDatum (C : Cv K Ω) {C' : Cv K Ω} (P : C'.CurvePlace₂) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (X : C.Dv) : Prop :=
  X ∈ B.DegreeZeroDivisors Ω C.F ∧ C.fl X ≤ C'.ptF (k0 K k Ω) P ∧ ¬ C.fl X ≤ k0 K k Ω ∧
    eX ρ ε X - Fintype.card G • X ∈ B.Prin Ω C.F

variable (k) in
def Cor (C : Cv K Ω) {C' : Cv K Ω} (P : C'.CurvePlace₂) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)) (ε : G → ℤ) (X : C.Dv) : Prop :=
  IsPointFieldDivisorDatum k C P ρ ε X ∧ ∀ (g : G) (σ : Ω ≃ₐ[K] Ω), (∀ c ∈ k0 K k Ω, σ c = c) →
    C'.gp σ P = B.HPlace.push (ka (ρ' g)) P →
    C.fl (C.gs σ X - B.HDiv.push (ka (ρ g)) X) ≤ k0 K k Ω

def IsCartierCompatiblePair (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)) (ε : G → ℤ)
    (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0) : Prop :=
  (∀ h h' : Δ.FormsWithBoundedPoles 0, (h' : C.F) = Δ.CartierOperator p h → ((A h' : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.CartierOperator p (A h)) ∧
    (∀ η η' : Δ'.FormsWithBoundedPoles 0, (η' : C'.F) = Δ'.CartierOperator p η → ((B η' : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.CartierOperator p (B η)) ∧
    (∀ (g : G) (h h₂ : Δ.FormsWithBoundedPoles 0), (h₂ : C.F) = Δ.sh (ρ g) h →
      ((A h₂ : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.sh (ρ' g) (A h)) ∧
    (∀ (g : G) (η η₂ : Δ'.FormsWithBoundedPoles 0), (η₂ : C'.F) = Δ'.sh (ρ' g) η →
      ((B η₂ : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.sh (ρ g) (B η)) ∧
    (∀ h h₂ : Δ.FormsWithBoundedPoles 0, (h₂ : C.F) = Δ.eh ρ ε h → A h₂ = Fintype.card G • A h) ∧
    ∀ η : Δ'.FormsWithBoundedPoles 0, Δ.eh ρ ε (B η) = Fintype.card G • ((B η : Δ.FormsWithBoundedPoles 0) : C.F)

def IsCartierCompatibleFormMapPair (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)) (ε : G → ℤ)
    (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0) : Prop :=
  IsCartierCompatiblePair p Δ Δ' ρ ρ' ε A B ∧
  ∀ (D : Ω → Ω) (ks : C.F → Ω) (ks' : C'.F → Ω), DerOn (⊥ : IntermediateField K Ω).toSubfield D →
    Δ.IsKodairaSpencerMap ⊥ D ks → Δ'.IsKodairaSpencerMap ⊥ D ks' →
    ∀ (h : Δ.FormsWithBoundedPoles 0) (η : Δ'.FormsWithBoundedPoles 0), ks' ((A h : C'.F) * η) = -ks ((h : C.F) * (B η : C.F))

end R

def CurveAutomorphismProperties : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ γ ∈ RationalAutomorphisms k C,
    (∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.sh γ h ∈ Δ.FormsWithBoundedPoles 0) ∧ (∀ h : C.F, Δ.sh 1 h = h) ∧
    (∀ γ₂ ∈ RationalAutomorphisms k C, ∀ h : C.F, Δ.sh (γ₂ * γ) h = Δ.sh γ₂ (Δ.sh γ h)) ∧
    (∀ h : C.F, Δ.CartierOperator p (Δ.sh γ h) = Δ.sh γ (Δ.CartierOperator p h)) ∧
    (∀ f : C.F, Δ.sh γ (Δ.dl f) = Δ.dl (γ f)) ∧
    (∀ (V : C.CurvePlace₂) (h : C.F), Δ.rs (B.HPlace.push (ka γ) V) (Δ.sh γ h) = Δ.rs V h) ∧
    (∀ L : IntermediateField K Ω, k0 K k Ω ≤ L →
      (∀ f : C.F, f ∈ C.FunctionSubfieldOver L ↔ γ f ∈ C.FunctionSubfieldOver L) ∧ (∀ X : C.Dv, X ∈ RationallySpannedDivisors C L → B.HDiv.push (ka γ) X ∈ RationallySpannedDivisors C L) ∧
      (∀ V : C.CurvePlace₂, C.IsRationalPointOver L V → C.IsRationalPointOver L (B.HPlace.push (ka γ) V)) ∧
      ∀ X : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F → C.fl X ≤ L → C.fl (B.HDiv.push (ka γ) X) ≤ L) ∧
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
      ∀ V : C.CurvePlace₂, C.gp σ (B.HPlace.push (ka γ) V) = B.HPlace.push (ka γ) (C.gp σ V)) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
      ∀ x : C.CurvePlace₂, rp (B.HPlace.push (ka γ) x) = B.HPlace.push (ka γ) (rp x)

def SrG : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    (∀ γ ∈ RationalAutomorphisms k C, ∀ (A₂ : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B₂ : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
      IsForwardDifferentialMap k Δ Δ' P (PadicSections.B.HDiv.push (ka γ) X) A₂ → IsBackwardDifferentialMap k p Δ Δ' P (PadicSections.B.HDiv.push (ka γ) X) B₂ →
      (∀ h h₂ : Δ.FormsWithBoundedPoles 0, (h₂ : C.F) = Δ.sh γ h → A₂ h₂ = A h) ∧
        ∀ η : Δ'.FormsWithBoundedPoles 0, ((B₂ η : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.sh γ (B η)) ∧
    (∀ γ' ∈ RationalAutomorphisms k C', ∀ (A₂ : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B₂ : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
      IsForwardDifferentialMap k Δ Δ' (PadicSections.B.HPlace.push (ka γ') P) X A₂ → IsBackwardDifferentialMap k p Δ Δ' (PadicSections.B.HPlace.push (ka γ') P) X B₂ →
      (∀ h : Δ.FormsWithBoundedPoles 0, ((A₂ h : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.sh γ' (A h)) ∧
        ∀ η η₂ : Δ'.FormsWithBoundedPoles 0, (η₂ : C'.F) = Δ'.sh γ' η → B₂ η₂ = B η) ∧
    ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
      IsForwardDifferentialMap k Δ Δ' (C'.gp σ P) (C.gs σ X) A ∧ IsBackwardDifferentialMap k p Δ Δ' (C'.gp σ P) (C.gs σ X) B

def CurveAutomorphismStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (E₁ : IntermediateField K Ω) (X Y' : C.Dv),
    (E₁ = C'.ptF (k0 K k Ω) P ∨ ∀ a : Ω, a ∈ E₁ ↔ ∃ b ∈ C'.ptF (k0 K k Ω) P, a = b ^ p) →
    X ∈ RationallySpannedDivisors C E₁ → X ∈ B.DegreeZeroDivisors Ω C.F → IsBackwardDifferentialMap k p Δ Δ' P X 0 → Y' ∈ B.DegreeZeroDivisors Ω C.F →
    p • Y' - X ∈ B.Prin Ω C.F → eX ρ ε Y' - Fintype.card G • Y' ∈ B.Prin Ω C.F →
    ∀ a ∈ C.fl Y', a ^ p ∈ E₁

def Pair : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  C.IsCurveModelWithThetaCharacteristic → Jac →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ X : C.Dv, Cor k C P ρ ρ' ε X →
    ∃ (X' : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
      Cor k C P ρ ρ' ε X' ∧ IsPointFieldDegreeZeroDivisor k C P X' ∧ IsForwardDifferentialMap k Δ Δ' P X' A ∧ IsBackwardDifferentialMap k p Δ Δ' P X' B ∧
        (A ≠ 0 ∨ B ≠ 0)

def PP : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    Cor k C P ρ ρ' ε X → IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    IsCartierCompatibleFormMapPair p Δ Δ' ρ ρ' ε A B

end PadicSections.G.Mv
