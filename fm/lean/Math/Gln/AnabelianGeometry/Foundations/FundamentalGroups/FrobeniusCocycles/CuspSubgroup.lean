import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.SingleWeightLattice
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.IndependentCharacters

noncomputable section

namespace PadicSections.G.Kal

open B HR MultiplicityOne₂ FrattiniFrame Matrix

variable {K E : Type} [Field K] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
def ClosedCuspSubgroup (π : E →* HE.GK K) (c : Fin n → π.ker) (N : Subgroup π.ker) : Subgroup π.ker :=
  (Subgroup.closure {x | x ∈ N ∧ ∃ i f, f * x * f⁻¹ ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i}).topologicalClosure
def IsFilledLayer (l : ℕ) [Fact l.Prime] (π : E →* HE.GK K) (c : Fin n → π.ker) (N : Subgroup π.ker) {U : Type} [Group U] [TopologicalSpace U]
    (q : N →* U) : Prop :=
  IsOpen (N : Set π.ker) ∧ Continuous q ∧ Function.Surjective q ∧ (∀ x, q x = 1 ↔ (x : π.ker) ∈ ClosedCuspSubgroup π c N) ∧ R3 l (∅ : Set U)
def InducedByConjugation (π : E →* HE.GK K) (N : Subgroup π.ker) {U : Type} [Group U] (q : N →* U) (e : E) (ψ : MulAut U) : Prop :=
  ∀ x : N, ∃ y : N, (y : π.ker) = MulAut.conjNormal e (x : π.ker) ∧ q y = ψ (q x)
def CuspidalExtensionLayer : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (K E : Type) [Field K] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* HE.GK K) (c : Fin n → π.ker) (C : Cv l) lab al (p : ℕ) ph e, FrobeniusMarkingWitness π c C (Set.range lab) lab p al ph e →
  (∃ m, R3 l {x : frattiniSeries₂ π.ker l m | (x : π.ker) ∈ ClosedCuspSubgroup π c (frattiniSeries₂ π.ker l m)}) ∧
  ∀ (N : Subgroup π.ker) (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U] (q : N →* U) ψ, IsFilledLayer l π c N q → InducedByConjugation π N q e ψ →
    Gd l ψ p ∧ (∃ (R : Type) (_ : Finite R) (red : N → R), ∀ x x' : N, (∃ y, IsFrobeniusAtPoint π c C lab al p (((x : π.ker) : E) * e) y) →
      (∃ y, IsFrobeniusAtPoint π c C lab al p (((x' : π.ker) : E) * e) y) → red x = red x' → ∃ a, q x' = a⁻¹ * q x * ψ a) ∧
    (p.Prime → (∀ u, u⁻¹ * ψ u ∈ frattiniSeries₂ U l 3) → ∀ (x : N) y y', IsFrobeniusAtPoint π c C lab al p e y → IsFrobeniusAtPoint π c C lab al p (((x : π.ker) : E) * e) y' →
      (∃ a, q x = a⁻¹ * ψ a) → y = y')
def CuspidalExtensionLayerReduction : Prop := FrattiniRigidityAnyCusps → ThreeCharactersIffHyperbolic → FilledLayerGenusFrobenius → FrobeniusStablePlacesOverOnePoint → CuspidalExtensionLayer

end PadicSections.G.Kal
