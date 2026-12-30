import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CurveTowers.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaDefs

noncomputable section
namespace ProPGrothendieck.SO.CurveTowers₂
open IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E]
def IsCompleteCurveFloor {N N' : Subgroup E} [N.Normal] [N'.Normal] {k κ Ω : Type} [Field k] [Field κ] [Algebra k κ] [Field Ω] [Algebra k Ω] (ρ : (κ ≃ₐ[k] κ) →* E ⧸ N) (M : IntermediateField k Ω) (ρ' : (Ω ≃ₐ[M] Ω) →* E ⧸ N') : Prop :=
  Cv M ∅ ∧ Continuous ρ' ∧ (Ge M).map ρ' = N.map (QuotientGroup.mk' N') ∧ (∀ u : Ge M, ρ' u = 1 ↔ u ∈ MaxProPUnramifiedKernel M ∅ p) ∧ ∃ θ : κ →ₐ[k] Ω, ∀ t : κ ≃ₐ[k] κ, (∃ s : Ω ≃ₐ[M] Ω, ∀ y, θ (t y) = s (θ y)) ∧
    ∀ (s : Ω ≃ₐ[M] Ω) (e : E), (∀ y, θ (t y) = s (θ y)) → ρ' s = e → ρ t = e
def HasCurveFloors (N : ℕ → Subgroup E) [∀ i, (N i).Normal] : ℕ → ∀ (i : ℕ) (k κ : Type) [Field k] [Field κ] [Algebra k κ], ((κ ≃ₐ[k] κ) →* E ⧸ N i) → Prop
  | 0 => fun _ _ _ _ _ _ _ => True
  | n + 1 => fun i k _ _ _ _ ρ => ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M : IntermediateField k Ω) (ρ' : _), IsCompleteCurveFloor p ρ M ρ' ∧ HasCurveFloors N n (i + 1) M Ω ρ'
def HasInfiniteOuterImageOnFloor (D N N' : Subgroup E) : Prop := (∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (f : N →* Y.Q), Continuous f ∧ Function.Surjective f ∧ f.ker.map N.subtype = N') ∧ ∃ᶠ e in nhds 1, e ∈ D ∧ ∀ q ∈ N, ∃ x ∈ N, e * x * e⁻¹ * (q * x * q⁻¹)⁻¹ ∉ N'
end
def ForallUnramifiedFloorQuotients (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [Group E] [TopologicalSpace E] (N : ℕ → Subgroup E) [∀ i, (N i).Normal] (i : ℕ), ((Ω ≃ₐ[F] Ω) →* E ⧸ N i) → Subgroup E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (N : ℕ → Subgroup E) [∀ i, (N i).Normal] i
    (ρ : (Ω ≃ₐ[F] Ω) →* E ⧸ N i), p ≠ 2 → (⊤ : IntermediateField ℚ K).FG → F = adjoin K A → IsClosed (N i : Set E) → Continuous ρ → Function.Surjective ρ → (∀ s : Ω ≃ₐ[F] Ω, MarkedSurfaceGroups.MemCodimOneInertia K A s → ρ s = 1) → T p K Ω E F N i ρ (((Ge F).map ρ).comap (QuotientGroup.mk' _))
def MovingTowerCurveCriterion : Prop := ForallUnramifiedFloorQuotients fun p _ _ Ω _ _ _ _ F _ _ N _ i ρ D => ∀ n, N (i + n) = ⊥ → (∀ m < n, HasInfiniteOuterImageOnFloor p D (N (i + m)) (N (i + m + 1))) → (HasCurveFloors p N n i F Ω ρ ↔ PadicHomsKillFibre p (N i).subtype)
def CurveTowerKillsFibre : Prop := ForallUnramifiedFloorQuotients fun p _ _ Ω _ _ _ _ F _ _ N _ i ρ _ => ∀ n, N (i + n) = ⊥ → HasCurveFloors p N n i F Ω ρ → PadicHomsKillFibre p (N i).subtype
def ST : Prop := ForallUnramifiedFloorQuotients fun p _ K _ _ _ _ _ F _ _ N _ i ρ D => HasInfiniteOuterImageOnFloor p D (N i) (N (i + 1)) → PadicHomsKillFibre p (N i).subtype → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra F Ω) (_ : Algebra K Ω) (_ : IsScalarTower K F Ω) (_ : IsAlgClosed Ω) (M : IntermediateField F Ω)
  (ρ' : (Ω ≃ₐ[M] Ω) →* _ ⧸ N (i + 1)) (A : Finset Ω), IsCompleteCurveFloor p ρ M ρ' ∧ M.restrictScalars K = adjoin K A ∧ ∀ s : Ω ≃ₐ[M] Ω, MarkedSurfaceGroups.MemCodimOneInertia K A s → ρ' s = 1
def CodimensionOneCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] (j : Y.Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (N : Subgroup E), (⊤ : IntermediateField ℚ K).FG → F = adjoin K A → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → N.Normal → N ⊓ j.range = ⊥ →
    (∀ s : Ω ≃ₐ[F] Ω, MarkedSurfaceGroups.MemCodimOneInertia K A s → s ∈ N.map π) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} {{1}} j π
def TM : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForallUnramifiedFloorQuotients fun p _ _ Ω _ _ _ _ F _ _ N _ i ρ D => p = q → N (i + 1) = ⊥ → HasInfiniteOuterImageOnFloor p D (N i) (N (i + 1)) → ¬ HasCurveFloors p N 1 i F Ω ρ
def OfT : Prop := (A.L0 → MarkedSurfaceGroups.GenericLineStatement → MarkedSurfaceGroups.PurelyTranscendentalDescent → CodimensionOneCriterion) ∧ (NodeGivesPadicHom → CodimensionOneCriterion → MarkedSurfaceGroups.TotalSpaceUnramifiedInCodimOne → ST) ∧ (IR.SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic → IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure → CurveTowerKillsFibre) ∧ (ST → CurveTowerKillsFibre → MovingTowerCurveCriterion)
end ProPGrothendieck.SO.CurveTowers₂
