import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.Defs

namespace PadicSections
namespace G
namespace MarkedLineTower₂

open B HR AffineCurveCorrespondences FermatCoverSystems Classical

noncomputable section

def Opb (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Z : Set (G0 p)) (C : Subgroup (HE.GK K × G0 p)) : Prop := IsClosed (C : Set (HE.GK K × G0 p)) ∧ IsOpen {g : HE.GK K | ∃ g', (g, g') ∈ C} ∧
  (∀ q ∈ C, ∀ m n : ℕ, 1 ≤ m → (∀ c : HE.Cl K, c ^ p ^ m = c → q.1 c = c ^ p ^ n) → ∀ c : Ω0 p, c ^ p ^ m = c → q.2 c = c ^ p ^ n) ∧ IsOpen {g' : G0 p | ∃ g, (g, g') ∈ C} ∧ ∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ Z

def IntertwinesOnTower {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (O : MarkedLine₃ p) (C : Subgroup (HE.GK K × G0 p)) (π : Ω0 p →+* HE.Cl K) : Prop := ∀ q ∈ C, ∀ x ∈ O.T, π (q.2 x) = q.1 (π x)

def Sdk (p : ℕ) (K : Type) [Field K] (S S' : HE.Cl K) : Prop := ∀ (i j : ℕ) (x x' : HE.Cl K), x ^ p ^ i = S → x' ^ p ^ i = S' → (IsSeparable K (x ^ p ^ j) ↔ IsSeparable K (x' ^ p ^ j))

def IntertwinerExistsUnique : Prop := FermatOpenGraph.HPk fun p _ _ K _ _ => ∀ (O : MarkedLine₃ p) C, O.IsTwoPowerMarkedLine → Opb p K O.MarkedLineKernelSubgroup C → (∃ π, IntertwinesOnTower O C π) ∧ ∀ π π', IntertwinesOnTower O C π → IntertwinesOnTower O C π' → (∀ c : k0 p, π c = π' c) → Sdk p K (π (yy p)) (π' (yy p)) → ∀ x ∈ O.T, π x = π' x

def ORC : Prop := FermatOpenGraph.HPk fun p _ _ K _ _ => ∀ (O : MarkedLine₃ p) (E : IntermediateField (K0 p) (Ω0 p)) (θ : RingAut (Ω0 p)), O.IsTwoPowerMarkedLine → FiniteDimensional (K0 p) E →
  (∀ x, (∀ g ∈ GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)), g (θ x) = θ x) ↔ x ∈ O.T) → Hom p K E

def MarkedLineOpenGraphInputs : Prop := MarkedLineEmbeddingExists ∧ IntertwinerExistsUnique ∧ ORC ∧ HomOfMarkedLine ∧ HyperellipticUnramifiedCovers

end

end MarkedLineTower₂
end G
end PadicSections
