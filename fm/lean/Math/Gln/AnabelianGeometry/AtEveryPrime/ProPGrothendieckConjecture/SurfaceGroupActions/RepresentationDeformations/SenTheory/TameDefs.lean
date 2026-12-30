import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace

section
variable {p : ℕ} [Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p))

def IsTameOpenInertiaSubgroupAtEveryPrime : Prop := 2 ≤ p ∧ IsOpen (T : Set (padicInertiaSubgroup p)) ∧ ¬ p ∣ T.index ∧ ∀ s : T, (p : ℤ_[p]) ∣ (cH s : ℤ_[p]) - 1
variable {X : FrAtEveryPrime p}

def IsOpenActionStableSubgroupAtEveryPrime (O : Subgroup X.Q) : Prop := IsOpen (O : Set X.Q) ∧ ∀ e, ∀ q ∈ O, X.κ e q ∈ O

def IsDifferenceNilpotentLayerAtEveryPrime (N : Subgroup X.Q) (L : ℕ) : Prop := ∀ f : X.Q → ZMod p, (∀ y, ∀ q ∈ N, f (y * q) = f y) → ∀ l, l.length = L → IteratedDifference₂ l f = 0

def SenExponentialRelationAtEveryPrime {n : Type} [Fintype n] [DecidableEq n] (Θ : Matrix n n ℂ_[p]) (c : ℂ_[p]) (P P' : Matrix n n ℂ_[p]) : Prop := ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ → exp (zC p l) = c → P' = exp (zC p l • Θ) * P

end

def SmallConstantsOnTowerAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p)), IsTameOpenInertiaSubgroupAtEveryPrime T → ∃ (γ : T) (B : ℝ), (cH γ : ℤ_[p]) = 1 + p ^ 2 ∧ ∀ᶠ m : ℕ in atTop,
  (∀ x ∈ CyclotomicLevelInvariants T m, ‖γ.1 • x - x‖ ≤ (p : ℝ) ^ (-1 / (p : ℝ) ^ m) * ‖x‖) ∧ ∀ f ∈ Lw T, ∃ a ∈ CyclotomicLevelInvariants T m, ∃ y ∈ Lw T, f = a + (γ.1 • y - y) ∧
    ‖a‖ ≤ (p : ℝ) ^ (B / (p : ℝ) ^ m) * ‖f‖ ∧ ‖y‖ ≤ (p : ℝ) ^ (B / (p : ℝ) ^ m) * ‖f‖

def LCAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (T : Subgroup (padicInertiaSubgroup p)), IsTameOpenInertiaSubgroupAtEveryPrime T → ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (ρ : T →* Matrix ι ι ℚ_[p]) (N : ℕ) (k : ι → Fin N), Continuous ρ → (∀ s i j, ‖ρ s i j‖ ≤ 1 ∧ (¬ k i < k j → ‖(ρ s - 1) i j‖ < 1)) → ∃ Θ, IsSenOperatorAtEveryPrime ρ Θ ∧ ∀ i j, ‖Θ i j‖ ≤ C * N ^ A

def BasisFreeInertiaBoundAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)), 2 ≤ p → IsOpen (H : Set (padicInertiaSubgroup p)) → ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (ρ : H →* Matrix ι ι ℚ_[p]) (N : ℕ) Θ, Continuous ρ → Up ρ N → IsSenOperatorAtEveryPrime ρ Θ → ∀ i j, ‖Θ i j‖ ≤ C * N ^ A

def BasisDualToPointsAtEveryPrime : Prop := ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => ∀ W : Submodule ℚ_[p] (X.Q → ℚ_[p]), FiniteDimensional ℚ_[p] W → (∀ f ∈ W, Continuous f ∧ ∀ e, f ∘ X.κ e ∈ W) →
  ∃ (d : ℕ) (ρ : _) (φ : Fin d → _) (x : Fin d → X.Q), TransformsByAtEveryPrime ρ φ ∧ Submodule.span ℚ_[p] (Set.range φ) = W ∧ (∀ i j, φ i (x j) = if i = j then 1 else 0) ∧ ∀ i q, ‖φ i q‖ ≤ 1

def ForAllLayerCohomologiesAtEveryPrime (R : ∀ (p : ℕ) [Fact p.Prime] (X : FrAtEveryPrime p) (ι : Type) [Fintype ι] [DecidableEq ι], (X.E →* Matrix ι ι ℚ_[p]) → (ι → X.Q → ℚ_[p]) → Subgroup X.Q → Prop) : Prop :=
  ForAllFrattiniTrivialActionsAtEveryPrime fun p _ X => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsByAtEveryPrime ρ φ → IsHomBasisExtendedByZeroAtEveryPrime O φ → R p X ι ρ φ O

def LayerCohomologyAtEveryPrime : Prop := (ForAllFrattiniTrivialActionsAtEveryPrime fun _ _ X => ∀ V : Subgroup X.Q, (IsOpen (V : Set X.Q) → ∃ O ≤ V, IsOpenActionStableSubgroupAtEveryPrime O ∧ O ≠ ⊤) ∧ (IsOpenActionStableSubgroupAtEveryPrime V → V.Normal ∧ ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsByAtEveryPrime ρ φ ∧ IsHomBasisExtendedByZeroAtEveryPrime V φ)) ∧
  ForAllLayerCohomologiesAtEveryPrime fun _ _ X ι _ _ ρ φ O => IsOpenActionStableSubgroupAtEveryPrime O ∧ IsOuterRepresentationAtEveryPrime ρ ∧ (∀ q ∈ O, ρ (X.j q) = 1) ∧ Fintype.card ι + 2 * O.index = 2 + O.index * (2 * X.g) ∧ (∀ q ∉ O, (ρ (X.j q)).trace = 2) ∧
    Function.Injective (cbAtEveryPrime φ) ∧ (∀ f, (∃ c, f = cbAtEveryPrime φ c) ↔ IsZeroExtendedHom O f) ∧ ∀ w Θ, IsNaturalTensorDerivation X.χ w Θ → ∀ q, Commute (bc (ρ (X.j q))) (Θ ι ρ)

def SenEigenvectorsAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]) Θ (k : ℤ) (u : ι → ℂ_[p]), 2 ≤ p →
  IsOpen (H : Set (padicInertiaSubgroup p)) → Continuous ρ → IsSenOperatorAtEveryPrime ρ Θ → (∀ᶠ s : H in nhds 1, bc (ρ s) *ᵥ (fun i => s.1 • u i) = zC p (cH s) ^ k • u) → Θ *ᵥ u = (k : ℂ_[p]) • u

def BasePointGroupDescriptionAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D,
  2 ≤ p → Cv F D → IsGalois F Ω ∧ ∃ (r : (Ω ≃ₐ[F] Ω) →* padicAbsGaloisGroup p) (ι : algebraicClosure K Ω →+* ℂ_[p]) (V : ValuationSubring Ω) (B : Subgroup (Ω ≃ₐ[F] Ω)), Continuous r ∧ r.ker = Ge F ∧
    (∀ s, cyclotomicCharacter Ω p s.toRingEquiv = padicCyclotomicChar (r s)) ∧ (∀ c, ‖ι c‖ = spectralNorm K _ c) ∧
    (∀ s (σ : ℂ_[p] ≃+* ℂ_[p]), Isometry σ → (∀ x y : algebraicClosure K Ω, (y : Ω) = s x → ι y = σ (ι x)) → ∀ z, σ z = r s • z) ∧
    SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ (∀ s, s ∈ B ↔ ∀ y, s y ∈ V ↔ y ∈ V) ∧ IsClosed (B : Set (Ω ≃ₐ[F] Ω)) ∧ (∀ s ∈ B, r s = 1 → ∀ y ∈ V, V.valuation (s y - y) < 1) ∧
    (∀ U ∈ nhds (1 : Ω ≃ₐ[F] Ω), ∀ᶠ t in nhds 1, ∃ s ∈ U, s ∈ B ∧ r s = t) ∧
    ∀ (E n : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype n] [DecidableEq n] (π : E →* (Ω ≃ₐ[F] Ω)) (ρ : E →* Matrix n n ℚ_[p]),
      Continuous π → IsOpen (π.range : Set (Ω ≃ₐ[F] Ω)) → Continuous ρ → (∀ e i j, ‖ρ e i j‖ ≤ 1) → (∀ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W → ∀ e, (∀ y ∈ W, W.valuation (π e y - y) < 1) → ρ e = 1) →
      ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelationAtEveryPrime Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
        EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) ρ (SenExponentialRelationAtEveryPrime Ξ) →
        ∀ Φ, IsHiggsFieldIndependent {A | ∀ e, Commute A (ρ e)} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2

end ProPGrothendieck.SurfaceGroupOuterActions.C
