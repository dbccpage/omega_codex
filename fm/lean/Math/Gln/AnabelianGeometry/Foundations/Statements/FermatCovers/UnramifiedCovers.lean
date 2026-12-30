import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Part02

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences PuncturedLineSections

noncomputable section

def TowerCorrespondenceIsGeometric : Prop := HPr fun p _ N => ∀ F C, Cro p N F C → ∃ π : Ω0 p →+* Ω0 p, ∀ q ∈ C, ∀ x ∈ OrbifoldTowerField p N, π (q.2 x) = q.1 (π x)
def LocalDataNearOne : Prop := HPr fun p _ N => ∀ F C, Cro p N F C → ∀ w : ValuationSubring (Ω0 p), w.valuation (yy p - 1) < 1 → ∃ Pa, IsPartnerRelation p N C w Pa
def Opa (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Z : Set (G0 p)) (C : Subgroup (HE.GK K × G0 p)) : Prop := IsClosed (C : Set (HE.GK K × G0 p)) ∧ (∀ g, ∃ g', (g, g') ∈ C) ∧
  (∀ q ∈ C, ∀ m n : ℕ, 1 ≤ m → (∀ c : HE.Cl K, c ^ p ^ m = c → q.1 c = c ^ p ^ n) → ∀ c : Ω0 p, c ^ p ^ m = c → q.2 c = c ^ p ^ n) ∧ IsOpen {g' : G0 p | ∃ g, (g, g') ∈ C} ∧ ∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ Z
def HPk (P : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (K : Type) [Field K] [CharP K p], Prop) : Prop :=
  HPr fun p _ N => ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], IsFunField ka K → P p N K
def EquivariantTowerEmbedding : Prop := HPk fun p _ N K _ _ => ∀ C, Opa p K (OrbifoldTripodKernel p N) C → ∃ π : Ω0 p →+* HE.Cl K, ∀ q ∈ C, ∀ x ∈ OrbifoldTowerField p N, π (q.2 x) = q.1 (π x)
def FermatCurveCoverEmbedding : Prop := HPk fun p _ N K _ _ => ∀ (a b : Ω0 p) (E : IntermediateField (K0 p) (Ω0 p)) C, a ^ N = yy p → b ^ N = 1 - yy p → a ∈ E → b ∈ E → FiniteDimensional (K0 p) E →
  (∀ g ∈ GeometricProLKernelSet p 2 (⟨IntermediateField.adjoin (K0 p) {a, b}, ∅⟩ : Cv (K0 p)), g ∈ E.fixingSubgroup) → Opa p K (GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p))) C → (∀ q ∈ C, q.2 ∈ E.fixingSubgroup) →
  ∃ π : Ω0 p →+* HE.Cl K, (∀ q ∈ C, ∀ x, (∀ g ∈ GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)), g x = x) → π (q.2 x) = q.1 (π x)) ∧ ∀ x ∈ E, ∃ n : ℕ, π x ^ p ^ n ∈ (algebraMap K (HE.Cl K)).range
def FermatFunctionFieldInTower : Prop := HOd fun p _ N => ∀ a b : Ω0 p, a ^ N = yy p → b ^ N = 1 - yy p → Fre p N (IntermediateField.adjoin (K0 p) {a, b})
def TowerEndomorphismReduction : Prop := LocalDataNearOne → PwE → TowerCorrespondenceIsGeometric
def TowerEmbeddingReduction : Prop := TowerCorrespondenceIsGeometric → EquivariantTowerEmbedding
def FermatCoverEmbeddingReduction : Prop := PwY → FermatFunctionFieldInTower → EquivariantTowerEmbedding → FermatCurveCoverEmbedding

end

end FermatCoverSystems
end G
end PadicSections
