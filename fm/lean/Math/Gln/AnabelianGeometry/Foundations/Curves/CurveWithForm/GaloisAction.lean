import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def gs (σ : Ω ≃ₐ[K] Ω) (X : C.Dv) : C.Dv := B.HDiv.push (C.lift σ) X

def gp (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) : C.CurvePlace₂ := B.HPlace.push (C.lift σ) V

def IsGaloisFixedDivisor (L : IntermediateField K Ω) (X : C.Dv) : Prop :=
  ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gs σ X = X

def IsGenericPointOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) : Prop :=
  ∀ f ∈ C.FunctionSubfieldOver L, f ∉ algebraMap Ω C.F '' (L : Set Ω) →
    ¬ (f ∈ V.1 ∧ ∃ a ∈ L, V.1.valuation (f - algebraMap Ω C.F a) < 1)

def ptF (L : IntermediateField K Ω) (V : C.CurvePlace₂) : IntermediateField K Ω :=
  IntermediateField.adjoin K ((L : Set Ω) ∪ {a | ∃ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 ∧ a = C.vl V f})

def IsIndependentGenericPoints (L : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂) : Prop :=
  ∀ j, C.IsGenericPointOver (L ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF L (P i)) (P j)

def Gen (L : IntermediateField K Ω) (X : C.Dv) : Prop :=
  Algebra.trdeg L (IntermediateField.adjoin L (C.fl X : Set Ω)) = C.g

def PlaceSumDivisor₂ (P : Fin C.g → C.CurvePlace₂) : C.Dv := ∑ j, Finsupp.single (P j) 1

def IsRationalFrame (L0 : IntermediateField K Ω) (Φ : C.Frm) : Prop :=
  (∀ V ∈ Φ.D₀.support, C.IsRationalPointOver L0 V) ∧
    ∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂), C.IsRationalPointOver L V → L0 ≤ L → Φ.t V ∈ C.FunctionSubfieldOver L

def EvC (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) : Prop :=
  ∃ ε : ℤˣ,
    (∀ (L : IntermediateField K Ω) (X : ↥(B.DegreeZeroDivisors Ω C.F)), IsAlgClosedFiniteTrdeg L → C.IsGaloisFixedDivisor L X →
      ((Additive.toMul (η X) : Ωˣ) : Ω) ∈ L) ∧
    ∀ X : ↥(B.DegreeZeroDivisors Ω C.F), ((Additive.toMul (η (-X)) : Ωˣ) : Ω) * d (C.κ - X) =
      ((ε : ℤ) : Ω) * ((Additive.toMul (η X) : Ωˣ) : Ω) * d (C.κ + X)

def IsJacobianOf (L0 : IntermediateField K Ω) (T : ThetaVarietyData K Ω) : Prop :=
  ∃ (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsRationalFrame L0 Φ ∧ IsThetaDeterminant Φ d ∧ C.EvC d η ∧
    (∀ X, T.ϑ X = ((Additive.toMul (η (i X)) : Ωˣ) : Ω) * d (C.κ + (i X : C.Dv))) ∧
    (∀ X, X ∈ T.Λ ↔ (i X : C.Dv) ∈ B.Prin Ω C.F) ∧
    (∀ (σ : Ω ≃ₐ[K] Ω) X, (i (σ • X) : C.Dv) = C.gs σ (i X)) ∧
    (∀ X, T.fl X = C.fl (i X)) ∧
    ∀ s : Sp Ω, s.IsSpecializationOver L0 → ∃ (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      C.IsCurveReductionAlong L0 s u rd rp ∧ ∀ X, (i (T.red s X) : C.Dv) = Finsupp.mapDomain rp (i X : C.Dv)

end Cv

def Fr : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∃ Φ : C.Frm, C.IsRationalFrame (k0 K k Ω) Φ

def GaloisActionFirstClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂), IsAlgClosedFiniteTrdeg L →
    ((∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V = V) ↔ C.IsRationalPointOver L V) ∧
    ({W | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ V = W}.Finite →
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V = V)

def J5 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X Y : C.Dv), X ∈ B.DegreeZeroDivisors Ω C.F → Y ∈ B.DegreeZeroDivisors Ω C.F →
    (C.fl X).FG ∧ (∀ y ∈ B.Prin Ω C.F, C.fl (X + y) = C.fl X ∧ C.fl y = ⊥) ∧
    (∀ σ : Ω ≃ₐ[K] Ω, C.fl (C.gs σ X) = (C.fl X).map σ.toAlgHom) ∧
    (∀ σ : Ω ≃ₐ[K] Ω, C.gs σ X - X ∈ B.Prin Ω C.F ↔ ∀ a ∈ C.fl X, σ a = a) ∧
    Algebra.trdeg K (C.fl X) ≤ C.g ∧ C.fl (X - Y) ≤ C.fl X ⊔ C.fl Y ∧
    ((∀ a ∈ C.fl X, a ^ p ∈ L) → C.fl (p • X) ≤ L)

def J6 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    (∃ P, C.IsIndependentGenericPoints L P) ∧
    (∀ X ∈ B.DegreeZeroDivisors Ω C.F, C.Gen L X ↔ ∃ P, C.IsIndependentGenericPoints L P ∧ X - (C.PlaceSumDivisor₂ P - C.nInf C.g) ∈ B.Prin Ω C.F) ∧
    ∀ P, C.IsIndependentGenericPoints L P →
      (∀ Q : Fin C.g → C.CurvePlace₂, ∃ s : Sp Ω, s.IsSpecializationOver L ∧ ∀ (u : ValuationSubring C.F) (rd : u →+* C.F)
        (rp : C.CurvePlace₂ → C.CurvePlace₂), C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → ∀ j, rp (P j) = Q j) ∧
      ∀ Q, C.IsIndependentGenericPoints L Q → ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ ∀ j, C.gp σ (P j) = Q j

def J6c : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (L : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂), IsAlgClosedFiniteTrdeg L → C.IsIndependentGenericPoints L P →
    C.ℓ (C.κ + C.PlaceSumDivisor₂ P - C.nInf C.g) = 0

def J8 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    (∀ V W : C.CurvePlace₂,
      rp V = W ↔ ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ W.1 → f ∈ V.1 ∧ s.SpecializesTo₂ (C.vl V f) (C.vl W f)) ∧
    (∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂), s.IsSpecializationOver L → IsAlgClosedFiniteTrdeg L → C.IsRationalPointOver L V → rp V = V) ∧
    ∀ (L : IntermediateField K Ω) (V : C.CurvePlace₂), IsAlgClosedFiniteTrdeg L → (∀ a b, s.SpecializesTo₂ a b → b ∈ L) → C.IsRationalPointOver L (rp V)

def J9 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ A : C.Dv, A ∈ B.DegreeZeroDivisors Ω C.F →
    (∀ X ∈ B.DegreeZeroDivisors Ω C.F, C.ℓ (C.κ + X + A) = 0 ↔ C.ℓ (C.κ + X) = 0) → A ∈ B.Prin Ω C.F

def GaloisActionSecondClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω), C.IsRationalFrame (k0 K k Ω) Φ → Cv.IsThetaDeterminant Φ d → ∃ η, C.EvC d η

def JsE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (E : C.Dv) (N : ℕ), IsSepClosed L →
    2 * (C.g : ℤ) + 1 ≤ (C.nInf N - E).deg →
    B.LSp (C.nInf N - E) = Submodule.span Ω ((B.LSp (C.nInf N - E) : Set C.F) ∩ C.FunctionSubfieldOver L) →
    ∃ y ∈ B.Prin Ω C.F, ∀ V ∈ (E + y).support, C.IsRationalPointOver L V

def J7a : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → ∀ (r : ℕ) (X : Fin r → T.M),
    ∃ Q : (Fin r → ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ v, T.ϑ (T.intLinearCombination v X) / (Q v : Ω) ∈ ⨆ j, T.fl (X j)

def J7b : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → ∀ (r : ℕ) (X : Fin r → T.M) (s : Sp Ω), s.IsSpecializationOver (k0 K k Ω) →
    ∃ Q Q' : (Fin r → ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ IsQuadraticUnitsFunction Q' ∧
      ∀ v, s.SpecializesTo₂ (T.ϑ (T.intLinearCombination v X) / (Q v : Ω)) (T.ϑ (T.intLinearCombination v fun j => T.red s (X j)) / (Q' v : Ω))

def JacobianTenthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → ∀ (L : IntermediateField K Ω) (A : T.M) (f : T.M → Ω),
    IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L A → f ∈ T.LevelOneThetaSections L A → ∃ a ∈ L, ∀ X, f X = a * T.ϑ (X + A)

def JacobianThirteenthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → ∃ C' : ℕ, ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M),
    IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L A → 2 ≤ n → Module.Finite L (Submodule.span L (T.Sec L n A)) ∧
      Module.finrank L (Submodule.span L (T.Sec L n A)) ≤ (C' * n) ^ C.g

def Jac : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∃ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T ∧ T.IsThetaVariety p k C.g

def ExistsTransposeMulEqNegOne : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], ∃ I : Matrix (Fin 4) (Fin 4) ℚ_[l], I.transpose * I = -1

def ZarhinTrickStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : Type) [Fintype n] [DecidableEq n] (Ψ : Matrix n n F)
    (I : Matrix (Fin 4) (Fin 4) F) (W : Submodule F (n → F)), IsUnit Ψ.det → Ψ.transpose = -Ψ →
    I.transpose * I = -1 →
    let act : Matrix (Fin 4) (Fin 4) F → (Fin 4 → n → F) → Fin 4 → n → F :=
      fun M x i => ∑ a, M i a • x a
    let Wp : Set (n → F) := {y | ∀ x ∈ W, x ⬝ᵥ Ψ.mulVec y = 0}
    let W4 : Set (Fin 4 → n → F) := {x | ∀ i, x i ∈ W}
    let Wp4 : Set (Fin 4 → n → F) := {y | ∀ i, y i ∈ Wp}
    let W' : Set ((Fin 4 → n → F) × (Fin 4 → n → F)) :=
      {z | ∃ x ∈ W4, ∃ y ∈ Wp4, z = (x + y, act I (x - y))}
    let B : (Fin 4 → n → F) × (Fin 4 → n → F) → (Fin 4 → n → F) × (Fin 4 → n → F) → F :=
      fun z z' => ∑ i, (z.1 i ⬝ᵥ Ψ.mulVec (z'.1 i) + z.2 i ⬝ᵥ Ψ.mulVec (z'.2 i))
    {z | ∀ z' ∈ W', B z' z = 0} = W' ∧
    Module.finrank F (Submodule.span F W') = 4 * Fintype.card n ∧
    (∀ (g : Matrix n n F) (a : F), a ≠ 0 → W.map (Matrix.toLin' g) = W →
      g.transpose * Ψ * g = a • Ψ →
      ∀ z ∈ W', ((fun i => g.mulVec (z.1 i), fun i => g.mulVec (z.2 i)) : (Fin 4 → n → F) × (Fin 4 → n → F)) ∈ W') ∧
    (fun z : (Fin 4 → n → F) × (Fin 4 → n → F) => z.1 - act I.transpose z.2) '' W' = W4

def PosDefQuadraticPadicRankStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (H : Type) [AddCommGroup H] (q : QuadraticMap ℤ H ℤ) (N : ℕ)
    (r : H →+ (Fin N → ℤ_[l])), q.PosDef →
    (∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u') →
    Module.Finite ℤ H ∧ ∀ v : Fin N → ℤ_[l], (l : ℤ_[l]) • v ∈ Submodule.span ℤ_[l] (Set.range r) →
      v ∈ Submodule.span ℤ_[l] (Set.range r)

end PadicSections.G.ThetaVarieties
