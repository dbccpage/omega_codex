import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.Levels
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement

noncomputable section

open scoped commutatorElement
open Pointwise Classical

namespace PadicSections
namespace G

variable {l : ℕ}

def gradedLevelRelations (D : SdDatum l) (k : ℕ) (N : Subgroup (DatumQuotientGroup D)) (n : ℕ) : AddSubgroup (LfM D.de k) :=
  (AddSubgroup.closure ({m | ∃ m' : LfM D.de k, m = n • m'} ∪
    {m | ∃ w w' : Fin (k + 1) → D.E, (∀ i, cgPt D N (w i) = cgPt D N (w' i)) ∧
      m = generatorBracketClass D k w - generatorBracketClass D k w'})).topologicalClosure

def boundedSupportsMap {Q Q' : Type} [DecidableEq Q'] (f : Q → Q') (k : ℕ) (y : BoundedSupports Q k) :
    BoundedSupports Q' k :=
  ⟨y.1.image f, Finset.card_image_le.trans y.2⟩

def IsGradedLevelSystem (D : SdDatum l) (k : ℕ) {A : Type} [AddCommGroup A] [DistribMulAction (DatumQuotientGroup D) A]
    [TopologicalSpace A] (π : LfM D.de k →+ A) (L : FiniteModuleLimit (DatumQuotientGroup D) A)
    (N : L.I → Subgroup (DatumQuotientGroup D)) (c : L.I → ℕ) : Prop :=
  L.Good ∧
  (∀ a, (N a).Normal ∧ IsOpen (N a : Set (DatumQuotientGroup D)) ∧ 1 ≤ c a ∧
    ∀ σ : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D, (N a).comap σ.toMonoidHom = N a) ∧
  (∀ a b, a ≤ b → N b ≤ N a ∧ c a ≤ c b) ∧
  (∀ U : Subgroup (DatumQuotientGroup D), IsOpen (U : Set (DatumQuotientGroup D)) → ∃ a, N a ≤ U) ∧
  (∀ a, Function.Surjective (fun m => L.p a (π m))) ∧
  (∀ a (m : LfM D.de k), L.p a (π m) = 0 ↔ m ∈ gradedLevelRelations D k (N a) (l ^ c a)) ∧
  ∃ C : ∀ a, BoundedSupports (DatumQuotientGroup D ⧸ N a) k → AddSubgroup (L.X a),
    (∀ a y, C a y = (AddSubgroup.closure {m | ∃ w : Fin (k + 1) → D.E,
      Finset.univ.image (fun i => cgPt D (N a) (w i)) = y.1 ∧ m = generatorBracketClass D k w}).map
        ((L.p a).comp π)) ∧
    (∀ a, DirectSum.IsInternal (C a)) ∧
    (∀ a, C a (emptySupport _ k) = ⊥) ∧
    (1 ≤ k → ∀ a (y : BoundedSupports (DatumQuotientGroup D ⧸ N a) k), y.1.card = 1 → C a y = ⊥) ∧
    (∀ a b (h : a ≤ b) (hN : N b ≤ N a) (y : BoundedSupports (DatumQuotientGroup D ⧸ N b) k) (x : L.X b),
      x ∈ C b y → L.t a b h x ∈ C a (boundedSupportsMap (Subgroup.quotientMapOfLE hN) k y)) ∧
    (∀ a (g : DatumQuotientGroup D) (y : BoundedSupports (DatumQuotientGroup D ⧸ N a) k) (m : L.X a), m ∈ C a y →
      g • m ∈ C a (g • y)) ∧
    (∀ a (N'' : Subgroup (DatumQuotientGroup D)), N''.Normal → IsOpen (N'' : Set (DatumQuotientGroup D)) →
      ∃ b, a ≤ b ∧ ∀ y : BoundedSupports (DatumQuotientGroup D ⧸ N b) k, y ≠ emptySupport _ k →
        MulAction.stabilizer (DatumQuotientGroup D) y ≤ N'') ∧
    (∀ a, ∀ g ∈ N a, ∀ x : L.X a, g • x = x)

def GradedPieceLevelSystemExists (l : ℕ) : Prop :=
  ∀ (D : SdDatum l), l.Prime → freeRankFormulaByCharacters D → sdRes D → characterLiftRankFormula D → ∀ k : ℕ,
    letI : DistribMulAction (DatumQuotientGroup D) (LfM D.de k) := quotientDistribMulAction D.de k
    ∃ (L : FiniteModuleLimit (DatumQuotientGroup D) (LfM D.de k)) (N : L.I → Subgroup (DatumQuotientGroup D)) (c : L.I → ℕ),
      IsGradedLevelSystem D k (AddMonoidHom.id _) L N c ∧ ∀ c0 : ℕ, ∃ a, c0 ≤ c a

def AbelianModPrimeLevelSystemExists (l : ℕ) : Prop :=
  ∀ (D : SdDatum l), l.Prime → freeRankFormulaByCharacters D → sdRes D → characterLiftRankFormula D →
    letI : DistribMulAction (DatumQuotientGroup D) (GradedPieceMod D.de 0 l) := GradedPieceMod_act D.de 0 l
    ∃ (L : FiniteModuleLimit (DatumQuotientGroup D) (GradedPieceMod D.de 0 l)) (N : L.I → Subgroup (DatumQuotientGroup D)),
      IsGradedLevelSystem D 0 (QuotientAddGroup.mk' (GradedPieceMultiples D.de 0 l)) L N (fun _ => 1)

end G
end PadicSections

end
