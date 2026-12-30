import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

def SeparatedContinuousMotion {Z J : Type} [TopologicalSpace Z] (δ : ℝ) (A : Z → J → ℂ) : Prop :=
  0 < δ ∧ (∀ z j l, j ≠ l → δ ≤ ‖A z j - A z l‖) ∧
    ∀ z, ∀ ε > 0, ∀ᶠ z' in 𝓝 z, ∀ j, ‖A z' j - A z j‖ < ε
def IsPlaneHomeomorphFamily {Z : Type} [TopologicalSpace Z] (Φ : Z → ℂ ≃ₜ ℂ) : Prop :=
  Continuous (fun w : Z × ℂ => Φ w.1 w.2) ∧ Continuous (fun w : Z × ℂ => (Φ w.1).symm w.2)
def Bump : Prop := ∀ (Z J : Type) [TopologicalSpace Z] (δ : ℝ) (A B : Z → J → ℂ),
  SeparatedContinuousMotion δ A → SeparatedContinuousMotion δ B → (∀ z j, ‖B z j - A z j‖ ≤ δ / 8) → ∃ Φ : Z → ℂ ≃ₜ ℂ, IsPlaneHomeomorphFamily Φ ∧
    (∀ z j, Φ z (A z j) = B z j) ∧
    ∀ z w, (∀ j, B z j ≠ A z j → δ / 2 ≤ ‖w - A z j‖) → Φ z w = w
def Iso : Prop := ∀ (K J : Type) [TopologicalSpace K] [CompactSpace K] (δ : ℝ)
  (A : K × unitInterval → J → ℂ), SeparatedContinuousMotion δ A → ∃ Φ : K × unitInterval → ℂ ≃ₜ ℂ, IsPlaneHomeomorphFamily Φ ∧
    (∀ k w, Φ (k, 0) w = w) ∧ (∀ k t j, Φ (k, t) (A (k, 0) j) = A (k, t) j) ∧
    ∀ k t w, (∀ j, (∀ s, A (k, s) j = A (k, 0) j) ∨ ∀ s, δ / 2 ≤ ‖w - A (k, s) j‖) → Φ (k, t) w = w

def tc {Z I : Type} [TopologicalSpace Z] (τ : C(Z, PlaneConfiguration I)) : C(PuncturedLineFamily τ, PlaneConfiguration (Option I)) :=
  ⟨fun w => ⟨fun o => o.elim w.1.2 (τ w.1.1).1, elim_inj (τ w.1.1) ⟨w.1.2, w.2⟩⟩,
    (PuncturedLineFamily.up_cont τ).subtype_mk _⟩

def Triv : Prop := ∀ (I : Type) [Finite I] (a : C(unitInterval × unitInterval, PlaneConfiguration I)),
  ∃ (Φ : unitInterval × unitInterval → ℂ ≃ₜ ℂ) (R : ℝ), IsPlaneHomeomorphFamily Φ ∧ (∀ w, Φ 0 w = w) ∧
    (∀ z j, Φ z ((a 0).1 j) = (a z).1 j) ∧ ∀ z w, R ≤ ‖w‖ → Φ z w = w
def Far : Prop := ∀ (Z I : Type) [TopologicalSpace Z] [Finite I] (a : C(Z, PlaneConfiguration I)),
  ∃ s : C(Z, PuncturedLineFamily a), ∀ z, (s z).1.1 = z ∧ (s z).1.2.im = 0 ∧ ∀ j, ‖(a z).1 j‖ < (s z).1.2.re
def Cnn : Prop := ∀ (I : Type) [Finite I], PathConnectedSpace (PlaneConfiguration I) ∧ HasSimplyConnectedBasis (PlaneConfiguration I) ∧
  PathConnectedSpace (M I) ∧ HasSimplyConnectedBasis (M I) ∧ ∀ a : PlaneConfiguration I, PathConnectedSpace (PuncturedLine a) ∧ HasSimplyConnectedBasis (PuncturedLine a)
def FibD : Prop := ∀ (Z I : Type) [TopologicalSpace Z] [Finite I] (a : C(Z, PlaneConfiguration I)),
  (∀ v w, SurjOn (umap (PuncturedLineFamily.pr a)) (DiscretePathClasses v w) (DiscretePathClasses (PuncturedLineFamily.pr a v) (PuncturedLineFamily.pr a w))) ∧
  ∀ z (u v : PuncturedLine (a z)), BijOn (umap (PuncturedLineFamily.fib a z)) (DiscretePathClasses u v)
    {g ∈ DiscretePathClasses (PuncturedLineFamily.fib a z u) (PuncturedLineFamily.fib a z v) | umap (PuncturedLineFamily.pr a) g = 1}
def Fib : Prop := ∀ (Z I : Type) [TopologicalSpace Z] [Finite I] (a : C(Z, PlaneConfiguration I)),
  (∀ v w, SurjOn (profinitePathMap (PuncturedLineFamily.pr a)) (P v w) (P (PuncturedLineFamily.pr a v) (PuncturedLineFamily.pr a w))) ∧
  ∀ z (u v : PuncturedLine (a z)), BijOn (profinitePathMap (PuncturedLineFamily.fib a z)) (P u v)
    {g ∈ P (PuncturedLineFamily.fib a z u) (PuncturedLineFamily.fib a z v) | profinitePathMap (PuncturedLineFamily.pr a) g = 1}
def ConfigurationSlice : Prop := ∀ (I : Type) (i j : I) (z w : ℂ), i ≠ j → z ≠ w → ∃ s : C(M I, PlaneConfiguration I),
  (∀ x, mk (s x) = x ∧ (s x).1 i = z ∧ (s x).1 j = w) ∧ IsHomeomorph (PuncturedLineFamily.up s) ∧
  IsHomeomorph (fun a : PlaneConfiguration I => (mk a, a.1 i,
    if h : a.1 j - a.1 i ≠ 0 then (⟨_, h⟩ : {c : ℂ // c ≠ 0}) else ⟨1, one_ne_zero⟩))
abbrev sm (I : Type) : I ↪ Option I := Function.Embedding.some
def TcH : Prop := ∀ I : Type, IsHomeomorph (tc (ContinuousMap.id (PlaneConfiguration I)))
def DiscreteFibrationVariant : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (u v : PuncturedLine a),
  BijOn (umap (lineToConf a)) (DiscretePathClasses u v) {g ∈ DiscretePathClasses (lineToConf a u) (lineToConf a v) | umap (forgetConfiguration (sm I)) g = 1}
def FibC : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (u v : PuncturedLine a),
  BijOn (profinitePathMap (lineToConf a)) (P u v) {g ∈ P (lineToConf a u) (lineToConf a v) | profinitePathMap (forgetConfiguration (sm I)) g = 1}
def FibM : Prop := ∀ (I : Type) [Finite I] [Nontrivial I] (a : PlaneConfiguration I) (u v : PuncturedLine a),
  BijOn (umap (inc a)) (DiscretePathClasses u v) {g ∈ DiscretePathClasses (inc a u) (inc a v) | umap (fg (sm I)) g = 1}
def FgOn : Prop := ∀ (I J : Type) [Finite I] (j : J ↪ I),
  (∀ a b, SurjOn (umap (forgetConfiguration j)) (DiscretePathClasses a b) (DiscretePathClasses (forgetConfiguration j a) (forgetConfiguration j b))) ∧
  ∀ a b, SurjOn (umap (fg j)) (DiscretePathClasses a b) (DiscretePathClasses (fg j a) (fg j b))
def MkK : Prop := ∀ (I : Type) [Finite I] (a b : PlaneConfiguration I) (γ : Path a a) (δ : Path b b),
  SurjOn (umap mk) (DiscretePathClasses a b) (DiscretePathClasses (mk a) (mk b)) ∧ SurjOn (profinitePathMap mk) (P a b) (P (mk a) (mk b)) ∧
  (Turn univ γ → {g ∈ DiscretePathClasses a a | umap mk g = 1} = Subgroup.zpowers (discretePathClass γ) ∧
    {g ∈ P a a | profinitePathMap mk g = 1} = range (zp (cls γ)) ∧
    (Turn univ δ → ∀ t ∈ DiscretePathClasses a b, t * discretePathClass γ = discretePathClass δ * t))
def ClusterTurnsExistAndConjugate : Prop := ∀ (I : Type) [Finite I] (A : Set I),
  (∀ (b : PlaneConfiguration I) (z : ℂ) (r : ℝ), (∀ i ∈ A, ‖b.1 i - z‖ < r) → (∀ i ∉ A, r < ‖b.1 i - z‖) →
    ∃ γ : Path b b, ∀ s : unitInterval, (∀ i ∈ A, (γ s).1 i =
      z + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (b.1 i - z)) ∧
      ∀ i ∉ A, (γ s).1 i = b.1 i) ∧
  ∀ (a b : PlaneConfiguration I) (γ : Path a a) (δ : Path b b), Turn A γ → Turn A δ →
    ∃ t ∈ DiscretePathClasses a b, t * discretePathClass γ = discretePathClass δ * t

structure ConfigurationFibrationFacts : Prop where
  hBump : Bump
  hIso : Iso
  hTriv : Triv
  hFar : Far
  completionFactA : Cnn
  hFibD : FibD
  hFib : Fib
  slc_holds : ConfigurationSlice
  coveringThirdLemma : TcH
  discreteFibrationVariant_holds : DiscreteFibrationVariant
  hFibC : FibC
  hFibM : FibM
  hFgOn : FgOn
  hMkK : MkK
  hTurnC : ClusterTurnsExistAndConjugate

end PadicSections.GrothendieckTeichmullerTheory.T
