import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.WeightsLieAlgebra
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.Classes
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.Rigidity

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

instance instAlgebraPadicIntAdjoin {l : ℕ} [Fact l.Prime] (z : Kb l) : Algebra ℤ_[l] (PadicIntAdjoin₂ z) :=
  inferInstanceAs (Algebra ℤ_[l] (Algebra.adjoin ℤ_[l] ({z} : Set (Kb l))))

section
variable {l : ℕ} [Fact l.Prime] {z : Kb l} {R R₀ : Type} [Ring R] [Algebra (PadicIntAdjoin₂ z) R] [Ring R₀] [Algebra (ZMod l) R₀] {ι : Type} [Fintype ι] [DecidableEq ι]
def HasInvariantKernelOnIdeal (D : CoefficientRingDerivationData l (PadicIntAdjoin₂ z) R R₀) (τ : R →ₗ[PadicIntAdjoin₂ z] (ι → PadicIntAdjoin₂ z)) : Prop := (∀ y : ι → PadicIntAdjoin₂ z, ∃ a ∈ D.I, τ a = y) ∧
  ∀ θ : R ≃ₐ[PadicIntAdjoin₂ z] R, D.GG 0 θ → ∀ a ∈ D.I, τ a = 0 → τ (θ a) = 0
def NonInnerCornerHypotheses {B : Type} [Group B] (D : CoefficientRingDerivationData l (PadicIntAdjoin₂ z) R R₀) (v : ℕ) (Θ : B →* (R ≃ₐ[PadicIntAdjoin₂ z] R)) (τ : R →ₗ[PadicIntAdjoin₂ z] (ι → PadicIntAdjoin₂ z)) (σ : B →* Matrix ι ι ℤ_[l])
    (S : Set B) : Prop := 3 ≤ v ∧ HasInvariantKernelOnIdeal D τ ∧ (∀ b, D.GG 0 (Θ b) ∧ ∀ a ∈ D.I, τ (Θ b a) = (σ b).map (algebraMap ℤ_[l] (PadicIntAdjoin₂ z)) *ᵥ τ a) ∧
  (∃ b ∈ S, D.IsFirstOrderDerivationExpansion v (Θ b) 1 0) ∧ ∀ a : Fin 4, ∃ b ∈ S, D.IsFirstOrderDerivationExpansion v (Θ b) 0 (Pi.single a 1)
end
def OkA (l g : ℕ) [Fact l.Prime] {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E] (α : E →* MulAut F) (ab : F → T0 l g) : Prop :=
  ∃ (z : Kb l) (R R₀ : Type) (_ : Ring R) (_ : Algebra (PadicIntAdjoin₂ z) R) (_ : Ring R₀) (_ : Algebra (ZMod l) R₀) (D : CoefficientRingDerivationData l (PadicIntAdjoin₂ z) R R₀) (v : ℕ) (B : Subgroup (MulAut F))
    (Θ : B →* (R ≃ₐ[PadicIntAdjoin₂ z] R)) (τ : R →ₗ[PadicIntAdjoin₂ z] (J g → PadicIntAdjoin₂ z)) (σ : B →* Matrix (J g) (J g) ℤ_[l]) (Q : Matrix (J g) (J g) ℤ_[l]),
    (∀ c : PadicIntAdjoin₂ z, ‖(c : Kb l)‖ ≤ 1) ∧ NonInnerCornerHypotheses D v Θ τ σ {b | ∃ e, α e = b ∧ ∀ f i, (l : ℤ_[l]) ^ 2 ∣ (ab (α e f) - ab f) i} ∧ Q.det ≠ 0 ∧
    (∀ (b : B) f, Q *ᵥ ab (b.1 f) = σ b *ᵥ (Q *ᵥ ab f)) ∧ (∀ q : F, MulAut.conj q ∈ B) ∧ (∀ b : B, Θ b = 1 ↔ ∃ q : F, b.1 = MulAut.conj q) ∧
    ∀ N : ℕ, ∃ r : ℕ, ∀ β : MulAut F, Continuous β → (∀ f, f⁻¹ * β f ∈ frattiniSeries₂ F l r) → ∃ h : β ∈ B, D.GG N (Θ ⟨β, h⟩)
def NonInnerCornerOnAlgebra : Prop := ∀ (l g : ℕ) [Fact l.Prime] (F E : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E] (α : E →* MulAut F) (x : J g → F)
    (ab : F → T0 l g) (t : Tor l (T0 l g)) (i₀ : Fin g) (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ)
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), IsSurfacePresentation₂ l x ab → IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → 5 ≤ l → 42 ≤ g → K0o U α ab t P → K3o U α ab t φ P → OkA l g α ab
def FrattiniTermConclusion : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (α : E →* MulAut F) (Fr : E → ℕ → Prop), 5 ≤ l → IsFrobeniusFrame l α Fr → (∀ q : F, ∃ e, α e = MulAut.conj q) → ∃ (j g : ℕ) (x : J g → frattiniSeries₂ F l j) (ab : frattiniSeries₂ F l j → T0 l g)
    (t : Tor l (T0 l g)) (i₀ : Fin g) (β : E →* MulAut (frattiniSeries₂ F l j)), 42 ≤ g ∧ IsSurfacePresentation₂ l x ab ∧ IsSupportedAtOneLetter i₀ t ∧ (∀ e u, (β e u : F) = α e u) ∧
    ∀ (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : frattiniSeries₂ F l j →* Aˣ) φ P, IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → K0o U β ab t P ∧ K1o U β ab t φ P
def NonInnerCornerOuter : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (O : Type) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O] (ev : A →* MulAut F) (pr : A →* O), IsContinuousOuterAutGroup l ev pr → 5 ≤ l →
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Fr : G → ℕ → Prop), CharactersDeterminedByWeight l Fr → DenseFrobeniusPowers.RelationHasDensePrimePowers Fr → ∀ ρ : G →* O, Continuous ρ →
    (∀ g p, Fr g p → OuterClassLiftCondition l ev pr (ρ g) p) → ∃ (z : Kb l) (R R₀ : Type) (_ : Ring R) (_ : Algebra (PadicIntAdjoin₂ z) R) (_ : Ring R₀) (_ : Algebra (ZMod l) R₀) (D : CoefficientRingDerivationData l (PadicIntAdjoin₂ z) R R₀) (v g : ℕ) (B : Subgroup O)
    (Θ : B →* (R ≃ₐ[PadicIntAdjoin₂ z] R)) (τ : R →ₗ[PadicIntAdjoin₂ z] (J g → PadicIntAdjoin₂ z)) (σ : B →* Matrix (J g) (J g) ℤ_[l]), (∀ c : PadicIntAdjoin₂ z, ‖(c : Kb l)‖ ≤ 1) ∧ 1 ≤ g ∧
    IsOpen (B : Set O) ∧ Function.Injective Θ ∧ NonInnerCornerHypotheses D v Θ τ σ {b | b.1 ∈ ρ.range} ∧ (∀ N : ℕ, {b : B | D.GG N (Θ b)} ∈ nhds (1 : B)) ∧
    ∀ (b : B) (p : ℕ), OuterClassLiftCondition l ev pr b.1 p → RootsHaveWeilWeight ((σ b).map (algebraMap ℤ_[l] (Kb l))).charpoly p 1 ∧ (∃ n : ℤ, (σ b).trace = n) ∧
      (σ b).det ^ 2 = (p : ℤ_[l]) ^ (2 * g)
def ExponentRational : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (M : Fin 2 → Matrix ι ι (Kb l)) (X c : Fin 2 → Matrix ι ι ℤ_[l]) (z : Fin 2 → Kb l),
  LinearIndependent ℤ_[l] X → (∀ a, (∀ i j, ‖(M a - 1) i j‖ ≤ ‖(l : Kb l)‖ ^ 2) ∧ IsUnit (c a) ∧ Filter.Tendsto (fun k : ℕ => ((l : Kb l) ^ k)⁻¹ • (M a ^ l ^ k - 1))
    Filter.atTop (nhds (z a • (X a).map (algebraMap ℤ_[l] (Kb l))))) →
  M 0 * (c 0).map (algebraMap ℤ_[l] (Kb l)) = M 1 * (c 1).map (algebraMap ℤ_[l] (Kb l)) → z 0 ∈ (algebraMap ℚ_[l] (Kb l)).range
def NonInnerCornerRingLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀]
    (D : CoefficientRingDerivationData l O R R₀) (v : ℕ), 3 ≤ v → (∀ φ, D.GG (D.e * (v + 2)) φ → D.IsFirstOrderDerivationExpansion v φ 0 0) ∧ ∀ φ (a : ℤ) (u : Fin 4 → ℤ), D.IsFirstOrderDerivationExpansion v φ a u → D.IsFirstOrderDerivationExpansion v φ⁻¹ (-a) (-u) ∧
    D.IsFirstOrderDerivationExpansion (v + 1) (φ ^ l) a u ∧ (∀ φ' a' u', D.IsFirstOrderDerivationExpansion v φ' a' u' → D.IsFirstOrderDerivationExpansion v (φ * φ') (a + a') (u + u')) ∧ ∀ a' u', D.IsFirstOrderDerivationExpansion v φ a' u' → (l : ℤ) ∣ a - a' ∧ ∀ i, (l : ℤ) ∣ u i - u' i
def NonInnerCornerOuterReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FrobeniusActionWeights → ExtensionFrame → CompletedSurfaceAlgebraExists → TruncatedMagnusAlgebra → AuxiliaryPrimeStatement₂ → FrattiniTermConclusion → ImageLieAlgebraWeights → NonInnerCornerOnAlgebra → NonInnerCornerOuter
def RigOf : Prop := NonInnerCornerOuter → ClassStatement₂ → ElementClassProperty → AuxiliaryStatementTwenty → ThmO → NonInnerCornerRingLemma → ExponentRational → CocycleEigenspaceProperty → ThreePrimesMatrixProperty → OuterActionRigidity

end OuterAction₂
end G
end PadicSections

