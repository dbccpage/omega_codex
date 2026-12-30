import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.OpenGraph

namespace PadicSections
namespace G
namespace MarkedLineTower₂

open B HR AffineCurveCorrespondences FermatCoverSystems Classical

noncomputable section

structure MarkedLine₃ (p : ℕ) [Fact p.Prime] where
  n : Option (k0 p) → ℕ
  a : ℕ
  Z : Cv (K0 p)

section
variable {p : ℕ} [Fact p.Prime] (O : MarkedLine₃ p)

def MarkedLine₃.IsTwoPowerMarkedLine : Prop := 1 ≤ O.a ∧ {v | O.n v ≠ 1}.Finite ∧ (∀ v, ∃ i, O.n v = 2 ^ i) ∧ (∀ c, O.n (some c) ≠ 1 → c ^ p ^ O.a = c) ∧ O.Z.F.toSubfield = SubfieldWithFiniteConstants p {yy p} O.a ∧
  (∀ w, Gd O.Z.F O.Z.S w ↔ ∃ v, TakesValueAt p w (yy p) v ∧ O.n v = 1) ∧ 2 < ∑ᶠ v, (1 - 1 / (O.n v : ℚ))

def MarkedLine₃.MarkedLineKernelSubgroup : Subgroup (G0 p) := (Subgroup.closure (GeometricProLKernelSet p 2 O.Z ∪ {g | ∃ (w : ValuationSubring (Ω0 p)) (i : G0 p) (v : Option (k0 p)), TakesValueAt p w (yy p) v ∧ HE.InertAt i w ∧ g = i ^ O.n v})).topologicalClosure

def MarkedLine₃.T : Set (Ω0 p) := {x | ∀ g ∈ O.MarkedLineKernelSubgroup, g x = x}

def MarkedLine₃.Fre (E : IntermediateField (K0 p) (Ω0 p)) : Prop := FiniteDimensional (K0 p) E ∧ (∀ x ∈ E, x ∈ O.T) ∧
  ∀ (w : ValuationSubring (Ω0 p)) (i : G0 p), w ≠ ⊤ → HE.InertAt i w → i ∈ E.fixingSubgroup → i ∈ O.MarkedLineKernelSubgroup

end

def Hom (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (E : IntermediateField (K0 p) (Ω0 p)) : Prop :=
  ∀ C, FermatOpenGraph.Opa p K (GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p))) C → (∀ q ∈ C, q.2 ∈ E.fixingSubgroup) →
  ∃ π : Ω0 p →+* HE.Cl K, (∀ q ∈ C, ∀ x, (∀ g ∈ GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)), g x = x) → π (q.2 x) = q.1 (π x)) ∧ ∀ x ∈ E, π x ∈ (algebraMap K (HE.Cl K)).range

def MarkedLineEmbeddingExists : Prop := FermatOpenGraph.HPk fun p _ _ K _ _ => ∀ (O : MarkedLine₃ p) C, O.IsTwoPowerMarkedLine → FermatOpenGraph.Opa p K O.MarkedLineKernelSubgroup C → ∃ π : Ω0 p →+* HE.Cl K, ∀ q ∈ C, ∀ x ∈ O.T, π (q.2 x) = q.1 (π x)

def HomOfMarkedLine : Prop := FermatOpenGraph.HPk fun p _ _ K _ _ => ∀ (O : MarkedLine₃ p) E, O.IsTwoPowerMarkedLine → O.Fre E → Hom p K E

def HyperellipticUnramifiedCovers : Prop := FermatOpenGraph.HPk fun p _ _ K _ _ => ∀ (f : Polynomial (k0 p)) (y : Ω0 p) (E₀ E : IntermediateField (K0 p) (Ω0 p)), f.Separable → 5 ≤ f.natDegree → y ^ 2 = Polynomial.aeval (yy p) f →
  E₀ = IntermediateField.adjoin (K0 p) (insert y (Set.range fun i => (f.coeff i : Ω0 p))) → E₀ ≤ E → FiniteDimensional (K0 p) E → (∀ g ∈ GeometricProLKernelSet p 2 (⟨E₀, ∅⟩ : Cv (K0 p)), g ∈ E.fixingSubgroup) → Hom p K E

end

end MarkedLineTower₂
end G
end PadicSections
