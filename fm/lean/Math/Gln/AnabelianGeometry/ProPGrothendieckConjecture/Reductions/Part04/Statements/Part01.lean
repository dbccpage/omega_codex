import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part04.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FunctionFieldTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.AlgebraicPointsStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ScalarConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part01.Lemmas

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.R
open Module IntermediateField Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.FourPuncturedLine Filter Matrix
open scoped commutatorElement PadicComplex Pointwise
section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) (m : ℕ) (θ ω : PadicAlgCl p) (r : X.E → Matrix (Fin 2) (Fin 2) (PadicAlgCl p))
def LevelElementSet : Set X.E := {g | (p : ℤ_[p]) ^ m ∣ χ (X.M.π g) ^ 2 - 1}
def IsRigidPlaneOfLevel : Prop := 2 ≤ m ∧ IsPrimitiveRoot θ (p ^ m) ∧ IsPrimitiveRoot ω 3 ∧ ContinuousOn r (LevelElementSet X m) ∧ (∀ g ∈ LevelElementSet X m, (∀ h ∈ LevelElementSet X m, r (g * h) = r g * r h) ∧ (r g).det = algebraMap ℚ_[p] _ (χ (X.M.π g) : ℤ_[p]) ∧
  ((p : ℤ_[p]) ∣ χ (X.M.π g) - 1 → ‖(r g).trace - 2‖ < 1)) ∧ ∀ i, (r (X.M.j (X.M.S.c i (ofAdd 1)))).trace = θ * ω ^ ![1, 0, 2] i + (θ * ω ^ ![1, 0, 2] i)⁻¹
def IsMemberCharacter (ψ : X.Q →* ℂ_[p]) : Prop := IsLocallyConstant ψ ∧ ∀ i : Fin 3, ψ (X.A.N.S.c (![0, 1, 3] i) (ofAdd 1)) = algebraMap _ _ (θ * ω ^ i.1)
def LoopTrivialOnCuspPairs : Prop := ∀ i : Fin 3, ∃ d ν q, X.A.N.π d = X.M.j (q * X.M.S.c i (ofAdd 1) * q⁻¹) ∧ (∀ l : X.Q →ₜ* Multiplicative ℤ_[p], l ν = l (X.A.N.S.c i.castSucc (ofAdd 1) * X.A.N.S.c 3 (ofAdd 1))) ∧
  ∀ k, ∃ u, Commute (if k = i.castSucc ∨ k = 3 then d * X.A.N.j ν else d) (X.A.N.j (u * X.A.N.S.c k (ofAdd 1) * u⁻¹))
def DeterminantInverseUpToFiniteOrder (ψ : X.Q →* ℂ_[p]) : Prop := ∀ e T, (p : ℤ_[p]) ^ m ∣ χ (X.M.π e) - 1 → X.LiftActsBy ψ e T → IsOfFinOrder (LinearMap.det T * algebraMap ℚ_[p] _ (χ (X.M.π e) : ℤ_[p]))
def PadicPointCondition (x : ℚ_[p]) : Prop := ‖x‖ < 1 ∨ ‖x + 1‖ = 3⁻¹
end
def A3 (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B] (χ : B →* ℤ_[p]ˣ), MovingFourthPointWithInvolution χ → Prop) : Prop := FourPuncturedLine.ForallMovingPointData fun p _ B _ _ χ X => p = 3 → Continuous χ → T p B χ X
def FourthReductionStatement : Prop := A3 fun p _ _ _ _ _ X => ∀ m θ ω, 2 ≤ m → IsPrimitiveRoot θ (p ^ m) → IsPrimitiveRoot ω 3 → ∃ r, IsRigidPlaneOfLevel X m θ ω r
def IrreducibleOnFiniteIndex : Prop := A3 fun _ _ _ _ _ χ X => ∀ m θ ω r, IsRigidPlaneOfLevel X m θ ω r → Nl (r ∘ X.M.j) Set.univ ∧ ∀ Γ Δ U : Subgroup X.E, ↑Γ ⊆ LevelElementSet X m → Nl r Γ → (∀ e, e ∈ Δ ↔ e ∈ Γ ∧ χ (X.M.π e) = 1) → U.relIndex Δ ≠ 0 → ∀ g ∈ Δ, ∀ h ∈ Δ, ¬ Commute (r g) (r h) → Nl r (U ⊓ Δ : Subgroup _)
def SlopeExistence : Prop := A3 fun p _ _ _ _ _ X => ∀ n, (∃ᶠ m in atTop, ∃ θ ω r c, IsRigidPlaneOfLevel X m θ ω r ∧ r (X.M.j n) = scalar _ c) → ∀ l : X.P →ₜ* Multiplicative ℤ_[p], l n = 1
def CornerStatement : Prop := A3 fun _ _ _ _ _ _ X => ∀ g h, Z.AreIndependentCuspMovers X g h → ∀ᶠ m in atTop, ∀ θ ω r, IsRigidPlaneOfLevel X m θ ω r → ¬ Commute (r g) (r h)
def MemberPlaneIsRigidPlane : Prop := A3 fun p _ _ _ _ χ X => LoopTrivialOnCuspPairs X → ∀ m θ ω r, IsRigidPlaneOfLevel X m θ ω r → (∃ ψ, IsMemberCharacter X θ ω ψ) ∧ ∀ ψ, IsMemberCharacter X θ ω ψ → ∃ β : Basis (Fin 2) ℂ_[p] (X.KernelEigenHomomorphismSpan ψ), ∀ e, (p : ℤ_[p]) ^ m ∣ χ (X.M.π e) - 1 → (∃ T, X.LiftActsBy ψ e T) ∧
  ∀ T, X.LiftActsBy ψ e T → (X.M.π e = 1 → IsOfFinOrder (LinearMap.det T)) ∧ ∃ c : ℂ_[p]ˣ, toLin β β ((r e).map (algebraMap _ _)) = c • T
variable (p : ℕ) [Fact p.Prime]
def E3 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (X : MovingFourthPointWithInvolution (cy p ℚ K)) (s s' : (K ≃ₐ[ℚ] K) →ₜ* X.E) (w : Ideal (𝓞 K)), p = 3 → (∀ g, X.M.π (s g) = g ∧ X.M.π (s' g) = g) → w.IsMaximal → (p : 𝓞 K) ∈ w →
  (∀ g, g • w = w → s' g = s g) → (∀ g ∈ (cy p ℚ K).ker, ∀ n (l : X.P →ₜ* Multiplicative ℤ_[p]), X.M.j n = s' g * (s g)⁻¹ → l n = 1) → s' = s
def ForAllFunctionFieldGaloisMaps (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))), ((Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E) → Prop) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [CharZero Ω] [IsAlgClosed Ω] (t : Ω) X j, p = 3 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → ArisesFromFunctionField (t := t) X j → G.ArisesFromTower X j → T Ω t X j
def LoopTrivialityStatement : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ _ X _ => LoopTrivialOnCuspPairs X
def DeterminantStatement₂ : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ _ X _ => ∀ β m ψ, X.IsCharacterOfSlopeAndLevel ψ β m → ¬ p ^ m ∣ β → DeterminantInverseUpToFiniteOrder X m ψ
def FifthReductionStatement : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ _ X _ => ∀ m θ ω r ψ, 3 ≤ m → IsRigidPlaneOfLevel X m θ ω r → IsMemberCharacter X θ ω ψ → DeterminantInverseUpToFiniteOrder X m ψ
def FinitelyRamified₃ : Prop := ForAllFunctionFieldGaloisMaps p fun Ω _ _ t X j => ∀ S m θ ω r, IsSectionPreimage p t S → IsRigidPlaneOfLevel X m θ ω r → ∃ N : ℕ, N ≠ 0 ∧ ∀ O : ValuationSubring Ω, (N : Ω)⁻¹ ∈ O → ∀ γ ∈ S, (∀ c ∈ O, IsAlgebraic ℚ c → O.valuation (γ c - c) < 1) → r (j γ) = 1
def LocalElementsExist : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ t X j => ∀ V e (x : ℚ_[p]), IsPadicPlaceAtPoint t V e x → PadicPointCondition x → ∃ g ∈ LocalGaloisElements t V e, ∃ h ∈ LocalGaloisElements t V e, Z.AreIndependentCuspMovers X (j g) (j h)
variable [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
def LocalClauses₂ : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ t X j => ∀ V e (x : ℚ_[p]), IsPadicPlaceAtPoint t V e x → ‖x‖ < 1 → ∀ᶠ m in atTop, ∀ θ ω r (ρ : (PadicAlgCl p ≃ₐ[Subfield.closure {θ + θ⁻¹}] PadicAlgCl p) →* _), IsRigidPlaneOfLevel X m θ ω r →
  (∀ γ ∈ LocalGaloisElements t V e, ∀ σ : PadicAlgCl p ≃ₐ[Subfield.closure {θ + θ⁻¹}] PadicAlgCl p, SmC V e γ σ → ρ σ = r (j γ)) → Pc ρ ∧ Ht ρ ∧ Nl ρ {σ | ∀ y, ‖σ y‖ = ‖y‖}
def SU : Prop := ForAllFunctionFieldGaloisMaps p fun _ _ _ t X j => ∀ V e (x : ℚ_[p]) S S', IsPadicPlaceAtPoint t V e x → ‖x‖ < 1 → IsSectionPreimage p t S → IsSectionPreimage p t S' → LocalGaloisElements t V e ⊆ S → LocalGaloisElements t V e ⊆ S' → ∀ᶠ m in atTop, ∀ θ ω r, IsRigidPlaneOfLevel X m θ ω r → IsNearSubgroup X j S S' fun n => ∃ c, r n = scalar _ c
omit [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] in
def U0 : Prop := ForAllFunctionFieldPlaces p fun Ω _ _ t S V e x => 1 ≤ ‖x + 1‖ → (∀ S', IsSectionPreimage p t S' → LocalGaloisElements t V e ⊆ S' → S' = S) ∧ ((∃ q : ℚ, x = q) → ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, (∀ y ∈ V, γ y ∈ V) → γ ∈ S)
def RigidPlaneImplications : Prop := (IrreducibleOnFiniteIndex → MemberPlaneIsRigidPlane ∧ SlopeExistence ∧ CornerStatement ∧ FinitelyRamified₃ p) ∧ (MemberPlaneIsRigidPlane → LoopTrivialityStatement p → DeterminantStatement₂ p → FifthReductionStatement p) ∧ (S.LocalGlobalComparisonTwo → IrreducibleOnFiniteIndex → CornerStatement → FinitelyRamified₃ p → LocalElementsExist p → LocalClauses₂ p → SU p) ∧ (p = 3 → FourthReductionStatement → SlopeExistence → E3 p → SU p → U0 p)
end ProPGrothendieck.GrothendieckReductions.R
