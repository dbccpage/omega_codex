import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CyclotomicCharacter.Defs
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.FunctionalEquation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ FrattiniFrame Matrix Polynomial

variable {F : Type} [Group F] [TopologicalSpace F]
def Gd (l : ℕ) (φ : MulAut F) (Q : ℕ) : Prop :=
  ∃ (C : Cv l) (al : towerGaloisGroup₂ C.k C.L C.A l ∅ ≃ₜ* F) (ph : twT C.k C.L C.A l ∅ ≃+* twT C.k C.L C.A l ∅),
    twHypS (∅ : Set (HPlace C.k C.L)) ∧ twFrob Q ph ∧ ∀ s s', twIsConj ph s s' → al s' = φ (al s)
def IsSurfacePresentation₂ (l : ℕ) [Fact l.Prime] {g : ℕ} (x : J g → F) (ab : F → T0 l g) : Prop :=
  IsPresented l F x {surfaceWord g} ∧ Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ ∀ i, ab (x i) = Pi.single i 1
def IsFrobeniusFrame (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] (α : G →* MulAut F) (Fr : G → ℕ → Prop) : Prop :=
  (Continuous fun q : G × F => α q.1 q.2) ∧ CharactersDeterminedByWeight l Fr ∧ DenseFrobeniusPowers.RelationHasDensePrimePowers Fr ∧ ∀ g p, Fr g p → Gd l (α g) p
def TwistedContinuousCocycles₂ {l g : ℕ} [Fact l.Prime] (ab : F → T0 l g) (t : Tor l (T0 l g)) : Submodule (Kb l) (F → Kb l) where
  carrier := {z | Continuous z ∧ ∀ a b, z (a * b) = z a + t.1 (ab a) * z b}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨hu.add hv, fun a b => ?_⟩
    simp only [Pi.add_apply, hu' a b, hv' a b]
    ring
  zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    refine ⟨hu.const_smul c, fun a b => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hu' a b]
    ring
def IsCocycleDeterminant {l g : ℕ} [Fact l.Prime] (ab : F → T0 l g) (t : Tor l (T0 l g)) (β : MulAut F) (d : Kb l) : Prop :=
  ∃ T : TwistedContinuousCocycles₂ ab t →ₗ[Kb l] TwistedContinuousCocycles₂ ab t, (∀ z f, (T z).1 f = z.1 (β f)) ∧ LinearMap.det T = d
def IsCompatibleFoxLift {l g : ℕ} [Fact l.Prime] {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] (D : FoxMatrixLiftData l g G G₀)
    (α : G₀ →* MulAut F) (x : J g → F) (ab : F → T0 l g) : Prop :=
  Function.Surjective D.π ∧ (∀ γ f, ab (α (D.π γ) f) = D.ρ γ *ᵥ ab f) ∧
  (∀ γ t, ∀ z ∈ TwistedContinuousCocycles₂ ab t, (fun j => z (α (D.π γ) (x j))) = (fun i => z (x i)) ᵥ* D.a γ t) ∧
  ∀ γ t d, t ≠ 1 → IsCocycleDeterminant ab t (α (D.π γ)) d → tw (D.ρ γ) t = t → (D.a γ t).det = D.v γ t * d
def TwistedCocycleSpaceProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F], ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab →
  ∀ t (w : J g → Kb l), w ⬝ᵥ ct t = 0 ↔ ∃! z : TwistedContinuousCocycles₂ ab t, ∀ i, z.1 (x i) = w i
def FrobeniusActionClosureProperties : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (Q : ℕ), Gd l φ Q → (∀ j, 1 ≤ j → Gd l (φ ^ j) (Q ^ j)) ∧ (∀ f, Gd l (MulAut.conj f * φ) Q) ∧
  (∀ m, IsOpen (frattiniSeries₂ F l m : Set F)) ∧ (⨅ m, frattiniSeries₂ F l m) = ⊥ ∧
  ∀ U : Subgroup F, IsOpen (U : Set F) → ∀ ψ : MulAut U, (∀ u, (ψ u : F) = φ u) → Gd l ψ Q
def FrameAutomorphismProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (Q : ℕ), Gd l φ Q → ∃ (g : ℕ) (x : J g → F) (ab : _), 2 ≤ g ∧ IsSurfacePresentation₂ l x ab
def FrobeniusActionAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (Q : ℕ), Gd l φ Q → ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab → ∀ U : Subgroup F, IsOpen (U : Set F) →
  ∀ g' (x' : J g' → U) ab', IsSurfacePresentation₂ l x' ab' → g' + U.index = U.index * g + 1
def FrobeniusActionWeights : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (p j : ℕ), Gd l φ (p ^ j) → ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab →
  ∀ A : Matrix (J g) (J g) ℤ_[l], (∀ f, ab (φ f) = A *ᵥ ab f) →
    RootsHaveWeilWeight (A.map (algebraMap ℤ_[l] (Kb l))).charpoly p j ∧ (∃ n : ℤ, A.trace = n) ∧ A.det ^ 2 = (p : ℤ_[l]) ^ (2 * j * g)
def FrobeniusActionOnCocycles : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (p j : ℕ), Gd l φ (p ^ j) → ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab →
  ∀ t, t ≠ 1 → (∀ f, t.1 (ab (φ f)) = t.1 (ab f)) → ∀ z ∈ TwistedContinuousCocycles₂ ab t, ∀ c e : Kb l,
    (∀ f, z (φ f) = c * z f + e * (t.1 (ab f) - 1)) → (∃ e', ∀ f, z f = e' * (t.1 (ab f) - 1)) ∨ IsWeilNumberOfWeight c p j
def FrobeniusActionDeterminant : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (Q : ℕ), Gd l φ Q → ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab →
  ∀ t d, t ≠ 1 → IsCocycleDeterminant ab t φ d → (∀ f, t.1 (ab (φ f)) = t.1 (ab f)) → ∃ N : ℕ, 1 ≤ N ∧ d ^ N = (Q : Kb l) ^ ((g - 1) * N)
def DeepFrobeniusCentralizerIsPowerLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (Q : ℕ), Gd l φ Q → Q.Prime → ∀ η : MulAut F, Continuous η → η * φ = φ * η →
  (∀ f, f⁻¹ * φ f ∈ frattiniSeries₂ F l 3 ∧ f⁻¹ * η f ∈ frattiniSeries₂ F l 3) → ∃ d, ∀ j, ∃ m : ℕ, ∀ f, (η f)⁻¹ * (d * (φ ^ m) f * d⁻¹) ∈ frattiniSeries₂ F l j
def CocycleModelProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G₀ : Type) [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [CompactSpace G₀] [T2Space G₀] (α : G₀ →* MulAut F) Fr, IsFrobeniusFrame l α Fr → ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab →
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (D : FoxMatrixLiftData l g G G₀),
    D.Fr = Fr ∧ D.X ∧ IsCompatibleFoxLift D α x ab
def FrobeniusFrameProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr → ∀ U : Subgroup F, IsOpen (U : Set F) →
  (∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g, g ∈ H ↔ ∀ u, α g u ∈ U ↔ u ∈ U) ∧ ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∀ β : H →* MulAut U, (∀ g u, (β g u : F) = α g u) → IsFrobeniusFrame l β fun g p => Fr g p
def HypothesisKOnOpenSubgroup : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr →
  ∃ (U : Subgroup F) (H : Subgroup G) (β : H →* MulAut U) (g : ℕ) (x : J g → U), IsOpen (U : Set F) ∧ IsOpen (H : Set G) ∧
    (∀ h u, (β h u : F) = α h u) ∧ 4 ≤ g ∧ IsPresented l U x {surfaceWord g} ∧ PureGroupHypothesis l g U x H β

end Kal
end G
end PadicSections
