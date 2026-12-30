import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerDefs

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
def PurityOverFactorialRing : Prop := ∀ (R K E : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K] [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]
  [FiniteDimensional K E] [IsGalois K E] (J : (E ≃ₐ[K] E) → Ideal (integralClosure R E) → Prop), (∀ σ q, J σ q ↔ ∀ b c : integralClosure R E, (c : E) = σ b → c - b ∈ q) →
  (∀ I : Ideal R, I ≠ ⊥ → (∀ D : Derivation ℚ R R, ∀ a ∈ I, D a ∈ I) → I = ⊤) → (∀ π : R, Prime π → ∀ q σ, q.IsPrime → q.under R = Ideal.span {π} → J σ q → σ = 1) → ∀ q σ, q ≠ ⊤ → J σ q → σ = 1
def InertiaPurity : Prop := ∀ X : Fd, ∃ A : Finset X.Ω, X.F = adjoin X.L A ∧ ∀ N : Subgroup X.G, N.Normal → IsClosed (N : Set X.G) → (∀ V j (t : Fin j → X.Ω), X.IsTranscendenceBasisValuation ∅ V t → ∀ g : X.G, IsInertiaElement₃ V g → g ∈ N) →
  ∀ V : ValuationSubring X.Ω, (∀ c, algebraMap X.L X.Ω c ∈ V) → (A : Set X.Ω) ⊆ V → ∀ g : X.G, IsInertiaElement₃ V g → g ∈ N
def MapsInertiaToInertia {X Y : Fd} (α : X.G ≃ₜ* Y.G) : Prop := ∀ V j (t : Fin j → X.Ω), X.IsTranscendenceBasisValuation ∅ V t → ∃ W : ValuationSubring Y.Ω, (∀ c ∈ Y.kb, c ∈ W) ∧ ∀ g : X.G, IsInertiaElement₃ V g → IsInertiaElement₃ W (α g)
def IK : Prop := ForAllGaloisIsosOverTowers fun _ _ α => MapsInertiaToInertia α
def ForAllRelativeGaloisIsos (T : ∀ (K Ω Ω' : Type) [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra K Ω'] (F : IntermediateField K Ω) (F' : IntermediateField K Ω'),
    (algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) → ((Ω ≃ₐ[F] Ω) ≃ₜ* (Ω' ≃ₐ[F'] Ω')) → Prop) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (K Ω Ω' : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω]
    (F' : IntermediateField K Ω') [Algebra.IsAlgebraic F' Ω'] (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) (α : (Ω ≃ₐ[F] Ω) ≃ₜ* (Ω' ≃ₐ[F'] Ω')) f d f' d', p ≠ 2 → HyperbolicCurves.IsGaloisTowerOverSubPadic p n K → HyperbolicCurves.MissesAlgebraicNumber K →
    (∀ s, ∀ x y : algebraicClosure K Ω', (y : Ω') = α s x → (e y : Ω) = s (e x)) → MapsInertiaToInertia (X := .mk K Ω F f d) (Y := .mk K Ω' F' f' d') α → T K Ω Ω' F F' e α
def Q3 : Prop := ForAllRelativeGaloisIsos fun K Ω Ω' _ _ _ _ _ F _ e α => ∀ u : Ω', Transcendental K u → ∃ θ : algebraicClosure K⟮u⟯ Ω' →+* Ω, (∀ (x : algebraicClosure K⟮u⟯ Ω') (c : algebraicClosure K Ω'), (x : Ω') = c → θ x = e c) ∧
  ∃ S : Finset Ω, ∀ g : Ω ≃ₐ[F] Ω, (∀ z ∈ S, g z = z) → ∀ x y : algebraicClosure K⟮u⟯ Ω', (y : Ω') = α g x → θ y = g (θ x)
def Q4 : Prop := ForAllRelativeGaloisIsos fun K Ω Ω' _ _ _ _ _ _ _ e α => ∃ θ : Ω' ≃+* Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ ∀ s x, θ (α s x) = s (θ x)
def TowerConstantFieldsCondition : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : Fd), p ≠ 2 → HaveTowerConstantFields p n X Y → P4 X.L ∧ P4 Y.L
def OfT : Prop := (PurityOverFactorialRing → ValuationRefinementAndExistence → InertiaPurity) ∧ (DK → ExistsCorrespondingValuation → ValuationIndependenceStatement → ResidueFieldValueGroupDimension → IK) ∧ (InertiaPurity → Q3) ∧ (Z0 → Q3 → Q4) ∧ (TowerGivesGroupChain → IK → Q4 → TowerConstantFieldsCondition) ∧ (TowerConstantFieldsCondition → DK → CorrespondingValuationPairExists → ReductionFromValuationPair → FieldIsoOfConstantIsoNearOne → ∀ n, BirationalGrothendieckOverTowers n)
end ProPGrothendieck.Birational₂
