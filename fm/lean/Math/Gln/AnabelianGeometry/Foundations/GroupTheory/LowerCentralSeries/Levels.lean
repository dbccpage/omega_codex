import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Filtration
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

open scoped commutatorElement
open Pointwise Classical

namespace PadicSections
namespace G

variable {l : ℕ}

def BoundedSupports (Q : Type) (k : ℕ) : Type := {y : Finset Q // y.card ≤ k + 1}

def emptySupport (Q : Type) (k : ℕ) : BoundedSupports Q k := ⟨∅, by simp⟩

instance boundedSupportsMulAction {G Q : Type} [Group G] [MulAction G Q] (k : ℕ) :
    MulAction G (BoundedSupports Q k) where
  smul g y := ⟨g • y.1, by rw [Finset.card_smul_finset]; exact y.2⟩
  one_smul y := Subtype.ext (one_smul G y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

def generatorConjugate (D : SdDatum l) (w : D.E) : D.E := w * D.de * w⁻¹

def generatorConjugateBracket (D : SdDatum l) : ∀ k : ℕ, (Fin (k + 1) → D.E) → D.E
  | 0, w => generatorConjugate D (w 0)
  | k + 1, w => ⁅generatorConjugateBracket D k (fun i => w i.castSucc), generatorConjugate D (w (Fin.last (k + 1)))⁆

theorem generatorConjugate_mem (D : SdDatum l) (w : D.E) : generatorConjugate D w ∈ LfJ D.de := by
  have h1 : D.de ∈ Subgroup.normalClosure ({D.de} : Set D.E) :=
    Subgroup.subset_normalClosure (Set.mem_singleton _)
  have h2 := (Subgroup.normalClosure_normal (s := ({D.de} : Set D.E))).conj_mem _ h1 w
  exact Subgroup.le_topologicalClosure _ h2

theorem generatorConjugateBracket_mem (D : SdDatum l) : ∀ (k : ℕ) (w : Fin (k + 1) → D.E), generatorConjugateBracket D k w ∈ ClosedLowerCentralSeries D.de k
  | 0, w => generatorConjugate_mem D (w 0)
  | k + 1, _ => Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (generatorConjugateBracket_mem D k _) (generatorConjugate_mem D _))

def generatorBracketClass (D : SdDatum l) (k : ℕ) (w : Fin (k + 1) → D.E) : LfM D.de k :=
  Additive.ofMul (QuotientGroup.mk ⟨generatorConjugateBracket D k w, generatorConjugateBracket_mem D k w⟩ : LowerCentralGradedQuotient D.de k)

def cgPt (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) (w : D.E) : DatumQuotientGroup D ⧸ N :=
  ((w : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N)

end G
end PadicSections

end
