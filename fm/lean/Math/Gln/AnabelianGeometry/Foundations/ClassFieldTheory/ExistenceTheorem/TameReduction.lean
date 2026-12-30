import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.CharacterSets

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def GaloisCharacterSet (l : ℕ) [Fact l.Prime] (M : Finset (B.HPlace ka K)) (n : ℕ) :
    Set (HE.GK K →* (PadicAlgCl l)ˣ) :=
  {et | IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) ∧ ∀ g, et g ^ n = 1}

def HeckeCharacterSet (l : ℕ) [Fact l.Prime] (M : Finset (B.HPlace ka K)) (n : ℕ) :
    Set (Ide ka K →* (PadicAlgCl l)ˣ) :=
  {ch | IsHecke M ch ∧ ∀ x, ch x ^ n = 1}

def HasEnoughConstants (p : ℕ) (M : Finset (B.HPlace ka K)) (n : ℕ) : Prop :=
  0 < n ∧ ¬ p ∣ n ∧ n ∣ Nat.card ka - 1 ∧ (∀ P ∈ M, P.deg = 1) ∧
    (∀ P ∈ M, ∀ P' ∈ M, ∃ (D Da : B.HDiv ka K) (a : K), a ≠ 0 ∧ B.IsDivOf ka K a Da ∧
      Finsupp.single P 1 - Finsupp.single P' 1 = (n : ℤ) • D + Da) ∧
    ∃ x0 : B.HPlace ka K, x0 ∉ M ∧ x0.deg = 1

def ArtinReciprocityCharacters : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), 0 < n → (¬ p ∣ n ∨ M = ∅) →
    ∀ et ∈ GaloisCharacterSet l M n, ∃ ch ∈ HeckeCharacterSet l M n, GalOf pi M ch et

def TameCharacterCount : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (n : ℕ), HasEnoughConstants (ka := ka) p M n →
    (HeckeCharacterSet l M n).Finite ∧ Nat.card (HeckeCharacterSet l M n) ≤ Nat.card (GaloisCharacterSet l M n)

def UnramifiedPCharacterCount : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ k : ℕ, (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ k)).Finite ∧
    Nat.card (HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ k)) ≤
      Nat.card (GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ k))

def TameExistenceDescent : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  (∀ (ka' K' : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K'] [Algebra ka' K'],
    B.IsFunField ka' K' → ∀ (pi' : B.HPlace ka' K' → K'ˣ), (∀ V, B.IsUnif V (pi' V : K')) →
    ∀ (M' : Finset (B.HPlace ka' K')) (n' : ℕ), HasEnoughConstants (ka := ka') p M' n' →
    ∀ ch' ∈ HeckeCharacterSet l M' n', ∃ et' ∈ GaloisCharacterSet l M' n', GalOf pi' M' ch' et') →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ), x0 ∉ M → x0.deg = 1 → 0 < n →
    ¬ p ∣ n → ∀ ch ∈ HeckeCharacterSet l M n, TrivAt x0 ch →
    ∃ et ∈ GaloisCharacterSet l M n, GalOf pi M ch et

theorem exists_galoisCharacter_galOf_of_heckeCharacter (hR : ArtinReciprocityCharacters) (hI : ChebotarevGaloisCharacterUnique)
    (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (M : Finset (B.HPlace ka K)) (n : ℕ) (hn : 0 < n) (hnp : ¬ p ∣ n ∨ M = ∅)
    (hfin : (HeckeCharacterSet l M n).Finite)
    (hcard : Nat.card (HeckeCharacterSet l M n) ≤ Nat.card (GaloisCharacterSet l M n))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hch : ch ∈ HeckeCharacterSet l M n) :
    ∃ et ∈ GaloisCharacterSet l M n, GalOf pi M ch et := by
  have hR' := hR l p hp hlp ka K hK pi hpi M n hn hnp
  have : Finite (HeckeCharacterSet l M n) := hfin.to_subtype
  let f : GaloisCharacterSet l M n → HeckeCharacterSet l M n := fun et =>
    ⟨(hR' et.1 et.2).choose, (hR' et.1 et.2).choose_spec.1⟩
  have hf : ∀ et, GalOf pi M (f et : Ide ka K →* (PadicAlgCl l)ˣ) et.1 := fun et =>
    (hR' et.1 et.2).choose_spec.2
  have inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hb := hf b
    rw [← hab] at hb
    exact hI l p hp hlp ka K hK pi hpi M _ _ _ (hf a) hb
  obtain ⟨et, het⟩ := (inj.bijective_of_nat_card_le hcard).2 ⟨ch, hch⟩
  refine ⟨et.1, et.2, ?_⟩
  have := hf et
  rw [het] at this
  exact this

theorem tameClassFieldExistence_of_count_descent (hR : ArtinReciprocityCharacters) (hI : ChebotarevGaloisCharacterUnique) (hB : TameCharacterCount) (hD : TameExistenceDescent) :
    TameClassFieldExistence := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M x0 ch hx0 hdeg hH hT ⟨n, hn, hpn, hord⟩
  obtain ⟨et, het, hG⟩ := hD l p hp hlp
    (fun ka' K' _ _ _ _ _ hK' pi' hpi' M' n' norms_le_uniformBound ch' hch' => by
      obtain ⟨hfin, hcard⟩ := hB l p hp hlp ka' K' hK' M' n' norms_le_uniformBound
      exact exists_galoisCharacter_galOf_of_heckeCharacter hR hI l p hp hlp ka' K' hK' pi' hpi' M' n' norms_le_uniformBound.1 (Or.inl norms_le_uniformBound.2.1)
        hfin hcard ch' hch')
    ka K hK pi hpi M x0 n hx0 hdeg hn hpn ch ⟨hH, hord⟩ hT
  exact ⟨et, hG, n, hn, hpn, het.2.2⟩

theorem unramifiedPClassFieldExistence_of_count (hR : ArtinReciprocityCharacters) (hI : ChebotarevGaloisCharacterUnique) (hP : UnramifiedPCharacterCount) : UnramifiedPClassFieldExistence := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi x0 ch hdeg hH hT ⟨k, hk⟩
  obtain ⟨hfin, hcard⟩ := hP l p hp hlp ka K hK k
  obtain ⟨et, -, hG⟩ := exists_galoisCharacter_galOf_of_heckeCharacter hR hI l p hp hlp ka K hK pi hpi ∅ (p ^ k)
    (pow_pos hp.pos k) (Or.inr rfl) hfin hcard ch ⟨hH, hk⟩
  exact ⟨et, hG⟩

theorem heckeCharacterHasGaloisCharacter_of_tame_unramified_count (hR : ArtinReciprocityCharacters) (hI : ChebotarevGaloisCharacterUnique) (hB : TameCharacterCount) (hD : TameExistenceDescent)
    (hP : UnramifiedPCharacterCount) : HeckeCharacterHasGaloisCharacter :=
  heckeCharacterHasGaloisCharacter_of_tame_unramified (tameClassFieldExistence_of_count_descent hR hI hB hD) (unramifiedPClassFieldExistence_of_count hR hI hP)

end FunctionFieldLFunctionRoots
end G
end PadicSections
