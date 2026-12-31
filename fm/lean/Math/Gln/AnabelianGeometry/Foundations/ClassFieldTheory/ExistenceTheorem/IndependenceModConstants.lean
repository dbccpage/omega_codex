import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.PPartReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def HasEnoughArtinSchreierModConst (l : ℕ) [Fact l.Prime] (p : ℕ) : Prop :=
  ∃ V : AddSubgroup K, (V : Set K).Finite ∧ (∀ a ∈ V, ∀ (z : K) (c : ka), z ^ p - z + algebraMap ka K c = a → a = 0) ∧
    (∀ a ∈ V, ∀ x : B.HPlace ka K, ∃ b : K, a - (b ^ p - b) ∈ x.1) ∧
    (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p).Finite ∧
    Nat.card (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p) ≤ p * Nat.card V ∧
    ∃ x0 : B.HPlace ka K, x0.deg = 1

def ArtinSchreierCountModConst : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
    HasEnoughArtinSchreierModConst (ka := ka) (K := K) l p →
    Nat.card (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p) ≤
      Nat.card (GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p)

def PPartExistenceDescentModConst : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  (∀ (ka' K' : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K'] [Algebra ka' K'],
    B.IsFunField ka' K' → ∀ (pi' : B.HPlace ka' K' → K'ˣ), (∀ V, B.IsUnif V (pi' V : K')) →
    HasEnoughArtinSchreierModConst (ka := ka') (K := K') l p →
    ∀ ch' ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka' K')) p,
      ∃ et' ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka' K')) p, GalOf pi' ∅ ch' et') →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (x0 : B.HPlace ka K) (k : ℕ), x0.deg = 1 →
    ∀ ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ k), TrivAt x0 ch →
    ∃ et ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ k), GalOf pi ∅ ch et

theorem unramifiedPClassFieldExistence_of_artinSchreierModConst (hR : ArtinReciprocityCharacters) (hI : ChebotarevGaloisCharacterUnique) (hB : ArtinSchreierCountModConst) (hD : PPartExistenceDescentModConst) : UnramifiedPClassFieldExistence := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi x0 ch hdeg hH hT ⟨k, hk⟩
  obtain ⟨et, -, hG⟩ := hD l p hp hlp
    (fun ka' K' _ _ _ _ _ hK' pi' hpi' norms_le_uniformBound ch' hch' => by
      have hc := hB l p hp hlp ka' K' hK' norms_le_uniformBound
      obtain ⟨V, -, -, -, hf, -, -⟩ := norms_le_uniformBound
      exact exists_galoisCharacter_galOf_of_heckeCharacter hR hI l p hp hlp ka' K' hK' pi' hpi' ∅ p hp.pos (Or.inr rfl)
        hf hc ch' hch')
    ka K hK pi hpi x0 k hdeg ch ⟨hH, hk⟩ hT
  exact ⟨et, hG⟩

theorem heckeCharacterHasGaloisCharacter_of_artinSchreierModConst (hId : BId) (hRD : GaloisCharacterReciprocity) (hB : TameCharacterCount) (hD : TameExistenceDescent) (hBP : ArtinSchreierCountModConst)
    (hDP : PPartExistenceDescentModConst) : HeckeCharacterHasGaloisCharacter :=
  heckeCharacterHasGaloisCharacter_of_tame_unramified (cFTame_holds_of hId hRD hB hD) (unramifiedPClassFieldExistence_of_artinSchreierModConst (artinReciprocityCharacters_of_reciprocity hId hRD) cFInjL_holds hBP hDP)

end FunctionFieldLFunctionRoots
end G
end PadicSections
