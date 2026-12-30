import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.LineDerivatives
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.CompletedAlgebra
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.WeightsLieAlgebra
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.NonInnerCorner
import Gln.AnabelianGeometry.Foundations.Curves.FiniteFields.FinitenessDuality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.CupProductDuality
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix FrattiniFrame
section
variable {l : ℕ} [Fact l.Prime] {g : ℕ} {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀]
def Z2 {F : Type} [Group F] [TopologicalSpace F] (ab : F → T0 l g) (t : Tor l (T0 l g)) (e : T0 l g →+ ℤ_[l]) (z₀ z₁ : F → Kb l) : Prop :=
  z₀ ∈ TwistedContinuousCocycles₂ ab t ∧ Continuous z₁ ∧ ∀ a b, z₁ (a * b) = z₁ a + t.1 (ab a) * (z₁ b + algebraMap ℤ_[l] (Kb l) (e (ab a)) * z₀ b)
def VanishingCocycleActionMatrix (D : FoxMatrixLiftData l g G G₀) (j : J g) (γ : G) (s : Tor l (T0 l g)) : Matrix (I0 j.1) (I0 j.1) (Kb l) :=
  (dn2 j (dd (Kal.tw (D.ρ γ) s)) * D.a γ⁻¹ (Kal.tw (D.ρ γ) s) * up2 j (dd s))ᵀ
def IsStabiliserMatrixFamily (D : FoxMatrixLiftData l g G G₀) (j : J g) (t : Tor l (T0 l g)) (H : Subgroup G) (P₀ : H →* Matrix (I0 j.1) (I0 j.1) (Kb l)) (P₁ : H → J g → Matrix (I0 j.1) (I0 j.1) (Kb l)) : Prop :=
  (∀ γ, γ ∈ H ↔ Kal.tw (D.ρ γ) t = t) ∧ ∀ (γ : H) (a b : I0 j.1), VanishesToOrderAt (fun s : Tor l (T0 l g) => (dd s j * dd (Kal.tw (D.ρ γ) s) j) ^ 2 *
    (VanishingCocycleActionMatrix D j γ s - P₀ γ - ∑ i, (s.1 (Pi.single i 1) / t.1 (Pi.single i 1) - 1) • P₁ γ i) a b) t 2
end
def DualNumberJetProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ (t : Tor l (T0 l g)) (e : T0 l g →+ ℤ_[l]),
  (∀ w₀ w₁ : J g → Kb l, (w₀ ⬝ᵥ ct t = 0 ∧ w₁ ⬝ᵥ ct t + w₀ ⬝ᵥ (fun i => PowerSeries.coeff 1 (cf (fun s : Tor l (T0 l g) => ct s i) t e)) = 0) ↔
    ∃! z : (F → Kb l) × (F → Kb l), Z2 ab t e z.1 z.2 ∧ ∀ i, z.1 (x i) = w₀ i ∧ z.2 (x i) = w₁ i) ∧
  ∀ z₀ z₁ : F → Kb l, Z2 ab t e z₀ z₁ → ∀ (γ : G') (j : J g), z₁ (α (D.π γ) (x j)) = ∑ i, (z₁ (x i) * D.a γ t i j + z₀ (x i) * PowerSeries.coeff 1 (cf (fun s => D.a γ s i j) t e))
def DualNumberProjection : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (j : J g) (t : Tor l (T0 l g)) (L : IntermediateField ℚ_[l] (Kb l)), dd t j ≠ 0 → (∀ y, t.1 y ∈ L) → ∃ (H : Subgroup G) (P₀ : H →* Matrix (I0 j.1) (I0 j.1) (Kb l)) (P₁ : H → J g → Matrix (I0 j.1) (I0 j.1) (Kb l)), IsStabiliserMatrixFamily D j t H P₀ P₁ ∧
  IsOpen (H : Set G) ∧ Continuous P₀ ∧ Continuous P₁ ∧ (∀ (γ : H) (a b : I0 j.1), P₀ γ = VanishingCocycleActionMatrix D j γ t ∧ P₀ γ a b ∈ L ∧ ∀ i, P₁ γ i a b ∈ L) ∧
  (∀ (γ δ : H) (b : J g), P₁ (γ * δ) b = P₁ γ b * P₀ δ + P₀ γ * ∑ a, algebraMap ℤ_[l] (Kb l) (D.ρ γ b a) • P₁ δ a) ∧ ∀ γ : H, D.ρ γ = 1 → ∀ i : J g,
    PowerSeries.coeff 1 (cf (tau D γ) t (Pi.evalAddMonoidHom (fun _ : J g => ℤ_[l]) i)) = (P₁ γ i).trace * (P₀ γ⁻¹).trace - (P₀ γ).trace * (P₀ γ⁻¹ * P₁ γ i * P₀ γ⁻¹).trace
def DualNumberJetDuality : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)) (cj : Kb l ≃ₐ[ℚ_[l]] Kb l)
    (H : Subgroup G') (P₀ : H →* Matrix (I0 i₀) (I0 i₀) (Kb l)) (P₁ : H → J g → Matrix (I0 i₀) (I0 i₀) (Kb l)), IsSupportedAtOneLetter i₀ t → cj (t.1 (Pi.single (i₀, true) 1)) * t.1 (Pi.single (i₀, true) 1) = 1 →
  IsStabiliserMatrixFamily D (i₀, true) t H P₀ P₁ → ∀ γ : H, D.ρ γ = 1 → dag cj (P₀ γ) * P₀ γ = 1 ∧ ((∃ c : Kb l, P₀ γ = c • 1) → ∀ b, dag cj (P₀ γ⁻¹ * P₁ γ b) = P₀ γ⁻¹ * P₁ γ b)
def DualNumberCocycleProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (i₀ : Fin g) (t : Tor l (T0 l g)) (cj : Kb l ≃ₐ[ℚ_[l]] Kb l) (P₀ : D.FoxRepresentationKernel →* Matrix (I0 i₀) (I0 i₀) (Kb l)), IsSupportedAtOneLetter i₀ t → cj (t.1 (Pi.single (i₀, true) 1)) * t.1 (Pi.single (i₀, true) 1) = 1 →
  IsGenericTorsionCharacter D t → (∀ γ : D.FoxRepresentationKernel, P₀ γ = VanishingCocycleActionMatrix D (i₀, true) γ t ∧ dag cj (P₀ γ) * P₀ γ = 1) → DenseOnTracelessHermitian cj (t.1 (Pi.single (i₀, true) 1)) P₀
def LowDegreeJets : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)) (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ)
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → (∀ (H : Subgroup G') (P₀ : H →* Matrix (I0 i₀) (I0 i₀) (Kb l)) (P₁ : H → J g → Matrix (I0 i₀) (I0 i₀) (Kb l)), IsStabiliserMatrixFamily D (i₀, true) t H P₀ P₁ → ∀ (γ : H) (a b : I0 i₀),
    (P (α (D.π γ))).1 a b - algebraMap (Kb l) A (P₀ γ a b) - ∑ i, P₁ γ i a b • U.xi i ∈ U.Fi 2) ∧ ∀ f ∈ ga F 2, (m f : A) - 1 ∈ U.Fi 3
def DualNumberCocycleBaseCase : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)) (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ)
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → Sim D ⊤ t → K0o U α ab t P
def FirstAuxiliaryGroupStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)) (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ)
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → IsGenericTorsionCharacter D t → K1o U α ab t φ P
def DualNumberJetReduction : Prop := FreeGroupAuxiliaryProperty → FoxCoordinatesOnFreeGroup → TwistedCocycleSpaceProperty → AuxiliaryStatementEighteen → LineDerivatives → DualNumberJetProperty
def DualNumberProjectionReduction : Prop := ChartMatrixIdentities → FirstStepStatement → LineDerivatives → DualNumberProjection
def NonScalarCornerSecondReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionWeights → FrobeniusFrameProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → ChartMatrixIdentities → DualNumberJetProperty → DualNumberProjection → OtherWeightCocyclePrincipal → NonScalarCornerSecond
def NonScalarCornerSixthReduction : Prop := ChartMatrixIdentities → DegreeTwoCoordinates → DualNumberJetProperty → NonScalarCornerSixth
def JetDualityOf : Prop := TwistedCocycleSpaceProperty → ChartMatrixIdentities → AuxiliaryStatementSeven → LineDerivatives → TorsionCupDuality → TorsionCupVanishing → DualNumberJetDuality
def DualNumberCocyclePropertyOf : Prop := ChartMatrixIdentities → AuxiliaryStatementSeven → AuxiliaryStatementTwentySeven → DualNumberCocycleProperty
def LowDegreeJetsOf : Prop := ChartMatrixIdentities → AuxiliaryStatementTen → TruncatedMagnusAlgebra → SurfaceAlgebraWordProperty → DualNumberJetProperty → LowDegreeJets
def DualNumberFirstImplication : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionWeights → FrobeniusFrameProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → DualNumberProjection → LowDegreeJets → PadicMatrixGroupPureProperty → DualNumberCocycleBaseCase
def DualNumberSecondImplication : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionWeights → FrobeniusFrameProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → SecondAuxiliaryStatement₂ → CyclotomicUniformizerExists → DualNumberProjection → DualNumberJetDuality → DualNumberCocycleProperty → LowDegreeJets → DegreeOneTermsReached → FirstAuxiliaryGroupStatement
def FrattiniTermConclusionOf : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FrobeniusFrameProperty → CocycleModelProperty → NonScalarCornerFirst → NonScalarCornerFourth → NonScalarCornerFifth → NonScalarCornerSixth → AuxiliaryKernelStatement → SymplecticBasisOfGenerators → GenericityIndependentOfGenerators → DualNumberCocycleBaseCase → FirstAuxiliaryGroupStatement → FrattiniTermConclusion
end OuterAction₂
end G
end PadicSections
