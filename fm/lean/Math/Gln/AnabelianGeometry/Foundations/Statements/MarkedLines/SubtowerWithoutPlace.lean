import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.Subtower

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

def _root_.PadicSections.G.Sa.AmbientTower₂.IsAdmissibleWithoutPlace {K : Type} [Field K] (A : AmbientTower₂ K) : Prop := FiniteDimensional K A.X.F ∧ (∀ g x, A.s g (A.c x) = A.c (g.1 x)) ∧ ∀ f, IsOpen {g : A.X.G | A.s g f = f}
def ForallMarkedLineWithoutPlace (R : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (A : AmbientTower₂ K) (_ : MarkedLine₂ A), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => l = 2 → ∀ (A : AmbientTower₂ K) (L : MarkedLine₂ A), A.IsAdmissibleWithoutPlace → L.B → R p K A L
def TowerIndicesAndGaloisNoPlace : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => (∀ P v m, A.IsPlaceOverConstants₃ P → A.HasValueAtPlace₇ P L.y v → L.HasMarkedOrderAt P m → ∃ π, RamifiedWittVectors.IsUniformiserOfSubfield L.M P π ∧ P.valuation (A.pa L.y v) = P.valuation π ^ m) ∧
  (∀ f ∈ L.M, (∀ P, A.IsPlaceOverConstants₃ P → ∃ g ∈ L.M, P.valuation f = P.valuation g ^ 2) → ∃ g ∈ L.M, g ^ 2 = f) ∧ (∀ f : L.M, (∀ σ ∈ L.P, σ f = f) → (f : A.T) ∈ A.ConstantAdjoinField L.y) ∧
  ∀ f : L.M, {g : L.M | ∃ σ ∈ L.P, σ f = g}.Finite ∧ ∃ e : ℕ, ∀ σ ∈ L.P, (σ ^ 2 ^ e) f = f
def UniqueSubtowerOfMapNoPlace : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => (∀ f ∈ L.M, f ∉ A.c.range → ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (o : Fin n → ℕ), 3 ≤ n → PtNorm a → (∀ i, ∃ e ≥ 1, o i = 2 ^ e) → (2 : ℚ) < ∑ i, (1 - 1 / (o i : ℚ)) →
    (∀ i P, A.IsPlaceOverConstants₃ P → A.HasValueAtPlace₇ P f (a i) → ∃ g ∈ L.M, P.valuation (A.pa f (a i)) = P.valuation g ^ o i) → ∃ (M : _) (y : _) (j : _), (⟨n, a, o, M, y, j⟩ : MarkedLine₂ A).B ∧ M ≤ L.M ∧ (y : A.T) = f) ∧
  ∀ (M : _) (y : _) (j : _), (⟨L.n, L.a, L.o, M, y, j⟩ : MarkedLine₂ A).B → (y : A.T) = L.y → M = L.M
def UnramifiedSubtowerCriterionNoPlace : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ L' : MarkedLine₂ A, L'.B → L'.M ≤ L.M → (L.y : A.T) ∈ L'.M → (∀ P π, A.IsPlaceOverConstants₃ P → RamifiedWittVectors.IsUniformiserOfSubfield L'.M P π → RamifiedWittVectors.IsUniformiserOfSubfield L.M P π) → L'.M = L.M
def SubtowerTransferWithoutPlace : Prop := ForallMarkedLineWithoutPlace fun p _ K _ _ A L => ∀ (L' : MarkedLine₂ A) (g : A.X.G), L'.B → L'.M ≤ L.M → g ∈ L.G → g ∈ L'.G → L.CommutesWithTowerGroup (A.s g) → L'.CommutesWithTowerGroup (A.s g)
def TowerIndicesReductionNoPlace : Prop := TowerGroupProperties → OTw → TowerIndicesAndGaloisNoPlace
def SubtowerSecondReduction : Prop := TowerGroupProperties → TowerIndicesAndGaloisNoPlace → UniqueSubtowerOfMapNoPlace
def UnramifiedSubtowerReductionNoPlace : Prop := TowerIndicesAndGaloisNoPlace → UnramifiedSubtowerCriterionNoPlace

end

end MarkedLineValuations
end G
end PadicSections
