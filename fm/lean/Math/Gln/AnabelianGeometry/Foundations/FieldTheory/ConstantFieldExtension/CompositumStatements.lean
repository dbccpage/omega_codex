import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.PowerInOpenSubgroup

noncomputable section

namespace PadicSections
namespace G

open HE

def CompositumWithConstants {K : Type} [Field K] (p : ℕ) (E : IntermediateField K (Cl K)) : Subfield (Cl K) :=
  Subfield.closure ((E : Set (Cl K)) ∪ kSet (K := K) p)

def GeometricFixedRadicial : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K], CharP (Cl K) p →
  ∀ (E : IntermediateField K (Cl K)), FiniteDimensional K E → ∀ z : Cl K,
    (∀ g ∈ E.fixingSubgroup, g ∈ barPart (K := K) p ⊤ → g z = z) →
    ∃ e : ℕ, z ^ (p ^ e) ∈ CompositumWithConstants p E

def NonConstantRootNotRadicial : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (E : IntermediateField K (Cl K)), FiniteDimensional K E →
    ∀ y : Cl K, y ∉ kSet (K := K) p →
    ∃ c : ℕ, ∀ w : Cl K, w ^ (l ^ c) = y → ∀ e : ℕ, w ^ (p ^ e) ∉ CompositumWithConstants p E

theorem fixedRootsImpliesConstant_of_radicial (h1 : GeometricFixedRadicial) (h2 : NonConstantRootNotRadicial) : FixedRootsImpliesConstant := by
  intro p l hp hl hpl ka K _ _ _ _ _ hF y U hU hy
  by_contra hyk
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hchar : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  obtain ⟨E, hfin, hE⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) _).1 (hU.mem_nhds U.one_mem)
  obtain ⟨c, hc⟩ := h2 p l hp hl hpl ka K hF E hfin y hyk
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos hl.pos c)
  obtain ⟨e, he⟩ := h1 p hp K hchar E hfin w (fun g hg hgb => hy c g (hE hg) hgb w hw)
  exact hc w hw e he

end G
end PadicSections

end
