import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.ConjugateBrackets

noncomputable section

open scoped commutatorElement
open Pointwise Classical

namespace PadicSections
namespace G

def FreeGeneratorsExtendProL (l : ℕ) : Prop :=
  ∀ (H G : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], l.Prime → CgProL l G → ∀ {d : ℕ} (x : Fin d → H),
    CgFreeOn l x → ∀ t : Fin d → G, ∃ φ : H →* G, Continuous φ ∧ ∀ i, φ (x i) = t i

def OpenSubgroupFreeGenerators (l : ℕ) : Prop :=
  ∀ (D : SdDatum l), l.Prime → freeRankFormulaByCharacters D → ∀ H : Subgroup D.E, IsOpen (H : Set D.E) →
    ∃ d : ℕ, 1 ≤ d ∧ CgD l (⊤ : Subgroup H) d ∧ ∀ x : Fin d → H,
      (∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup H),
        (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂) →
      CgFreeOn l x

def ExtendToSeparatingFamily (l : ℕ) : Prop :=
  ∀ (D : SdDatum l), l.Prime → freeRankFormulaByCharacters D → ∀ H : Subgroup D.E, IsOpen (H : Set D.E) →
    ∀ (h : H) (χ : H →* Multiplicative (ZMod l)), IsOpen (χ.ker : Set H) → χ h ≠ 1 →
      ∃ (d : ℕ) (x : Fin (d + 1) → H), x 0 = h ∧ CgFreeOn l x

def ConjugateIndicatorCharacters (l : ℕ) : Prop :=
  ∀ (D : SdDatum l), l.Prime → sdRes D → ∀ (N N' : Subgroup (DatumQuotientGroup D)) (c : ℕ),
    N.Normal → IsOpen (N : Set (DatumQuotientGroup D)) → N'.Normal → IsOpen (N' : Set (DatumQuotientGroup D)) → N' ≤ N →
    (0 < D.r ∨ l ^ c ∣ N'.relIndex N) → ∀ g : DatumQuotientGroup D ⧸ N,
      ∃ ch : N'.comap (QuotientGroup.mk' (sdJ D)) →* Multiplicative (ZMod (l ^ c)),
        IsOpen (ch.ker : Set (N'.comap (QuotientGroup.mk' (sdJ D)))) ∧
        ∀ w : D.E, ch ⟨generatorConjugate D w, le_comap_quotient_mk D N' (generatorConjugate_mem D w)⟩ =
          Multiplicative.ofAdd (if cgPt D N w = g then (1 : ZMod (l ^ c)) else 0)

def BracketBilinearModLevels (l : ℕ) : Prop :=
  ∀ (D : SdDatum l) (k n : ℕ) (u u' v v' : D.E), u ∈ ClosedLowerCentralSeries D.de k → u⁻¹ * u' ∈ levelRelationSubgroup D k n →
    v ∈ ClosedLowerCentralSeries D.de 0 → v⁻¹ * v' ∈ levelRelationSubgroup D 0 n → ⁅u, v⁆⁻¹ * ⁅u', v'⁆ ∈ levelRelationSubgroup D (k + 1) n

end G
end PadicSections

end
