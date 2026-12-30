import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.Levels

noncomputable section

open scoped commutatorElement
open Pointwise Classical

namespace PadicSections
namespace G

variable {l : ℕ}

def conjugateBy₂ {G : Type} [Group G] (z w : G) : G := w * z * w⁻¹

def conjugatesBracket {G : Type} [Group G] (z : G) : ∀ k : ℕ, (Fin (k + 1) → G) → G
  | 0, w => conjugateBy₂ z (w 0)
  | k + 1, w => ⁅conjugatesBracket z k (fun i => w i.castSucc), conjugateBy₂ z (w (Fin.last (k + 1)))⁆

def levelRelationSubgroup (D : SdDatum l) (k n : ℕ) : Subgroup D.E :=
  (ClosedLowerCentralSeries D.de (k + 1) ⊔ Subgroup.closure {x | ∃ y ∈ ClosedLowerCentralSeries D.de k, x = y ^ n}).topologicalClosure

def AutomorphismMapsBrackets (l : ℕ) : Prop :=
  ∀ (D : SdDatum l) (a : D.E ≃* D.E), Continuous a → (∀ x, x ∈ sdJ D ↔ a x ∈ sdJ D) →
    ∀ z : D.E, (a D.de)⁻¹ * z ∈ ClosedLowerCentralSeries D.de 1 → ∀ (k : ℕ) (w : Fin (k + 1) → D.E),
      (a (generatorConjugateBracket D k w))⁻¹ * conjugatesBracket z k (fun i => a (w i)) ∈ ClosedLowerCentralSeries D.de (k + 1)

def BracketOfPowerConjugates (l : ℕ) : Prop :=
  ∀ (D : SdDatum l) (z : D.E) (u n : ℕ),
    z⁻¹ * D.de ^ u ∈ (Subgroup.zpowers (D.de ^ n)).topologicalClosure →
    ∀ (k : ℕ) (w : Fin (k + 1) → D.E),
      ((generatorConjugateBracket D k w) ^ (u ^ (k + 1)))⁻¹ * conjugatesBracket z k w ∈ levelRelationSubgroup D k n

theorem le_comap_quotient_mk (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) :
    sdJ D ≤ N.comap (QuotientGroup.mk' (sdJ D)) := by
  intro x hx
  simp [Subgroup.mem_comap, (QuotientGroup.eq_one_iff x).mpr hx, one_mem]

def ProLRetractionOntoPoints (l : ℕ) : Prop :=
  ∀ (D : SdDatum l), l.Prime → freeRankFormulaByCharacters D → sdRes D → ∀ (N N' : Subgroup (DatumQuotientGroup D)) (c : ℕ),
    N.Normal → IsOpen (N : Set (DatumQuotientGroup D)) → N'.Normal → IsOpen (N' : Set (DatumQuotientGroup D)) → N' ≤ N →
    1 ≤ c → (0 < D.r ∨ l ^ c ∣ N'.relIndex N) →
    ∀ (Y : Finset (DatumQuotientGroup D ⧸ N)) (s : DatumQuotientGroup D ⧸ N → D.E), s ((1 : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N) = 1 →
      (∀ q, cgPt D N (s q) = q) →
      ∃ be : N'.comap (QuotientGroup.mk' (sdJ D)) →* D.E, Continuous be ∧
        (∀ x, be x ∈ sdJ D) ∧
        be ⟨D.de, le_comap_quotient_mk D N' (Subgroup.le_topologicalClosure _
          (Subgroup.subset_normalClosure (Set.mem_singleton _)))⟩ =
          (if ((1 : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N) ∈ Y then D.de else 1) ∧
        ∀ (k : ℕ) (w : Fin (k + 1) → D.E),
          (be ⟨generatorConjugateBracket D k w, le_comap_quotient_mk D N' (closedLowerCentralSeries_le_J D.de k (generatorConjugateBracket_mem D k w))⟩)⁻¹ *
            (if ∀ i, cgPt D N (w i) ∈ Y then generatorConjugateBracket D k (fun i => s (cgPt D N (w i))) else 1) ∈
            levelRelationSubgroup D k (l ^ c)

end G
end PadicSections

end
