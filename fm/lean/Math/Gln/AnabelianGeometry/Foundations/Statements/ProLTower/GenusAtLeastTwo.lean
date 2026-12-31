import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.OpenGraph
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Part02
import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

open B HR AffineCurveCorrespondences FermatCoverSystems

def G3l (p l : ℕ) [Fact p.Prime] (E : IntermediateField (K0 p) (Ω0 p)) : Prop := ∃ χ : G0 p → Fin 3 → ZMod l, ContinuousOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} ∧
  (∀ g ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, ∀ g' ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, χ (g * g') = χ g + χ g') ∧ (∀ g ∈ GeometricProLKernelSet p l (⟨E, ∅⟩ : Cv (K0 p)), χ g = 0) ∧ Set.SurjOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} Set.univ
def Opc (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Z : Set (G0 p)) (C : Subgroup (HE.GK K × G0 p)) : Prop := IsClosed (C : Set (HE.GK K × G0 p)) ∧
  IsOpen {g : HE.GK K | ∃ g', (g, g') ∈ C} ∧
  (∀ q ∈ C, ∀ m n : ℕ, 1 ≤ m → (∀ c : HE.Cl K, c ^ p ^ m = c → q.1 c = c ^ p ^ n) → ∀ c : Ω0 p, c ^ p ^ m = c → q.2 c = c ^ p ^ n) ∧
  ∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ Z
def GenusAtLeastTwoStatement : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], IsFunField ka K →
  ∀ (E : IntermediateField (K0 p) (Ω0 p)) (C : Subgroup (HE.GK K × G0 p)), FiniteDimensional (K0 p) E → G3l p l E → Opc p K (GeometricProLKernelSet p l (⟨E, ∅⟩ : Cv (K0 p))) C →
  (∀ q ∈ C, q.2 ∈ E.fixingSubgroup) → MarkedLineTower₂.Opb p K (GeometricProLKernelSet p l (⟨E, ∅⟩ : Cv (K0 p))) C ∨ ∀ q ∈ C, PuncturedLineSections.Geo p q.1 → q.2 ∈ GeometricProLKernelSet p l (⟨E, ∅⟩ : Cv (K0 p))

end ProLTower
end G
end PadicSections
