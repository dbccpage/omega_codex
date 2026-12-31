import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.TameUnramifiedSplitting

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def GaloisCharacterSetTrivialAt (l : ℕ) [Fact l.Prime] (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ) :
    Set (HE.GK K →* (PadicAlgCl l)ˣ) :=
  {et | IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) ∧
    (∀ g, et g ^ n = 1) ∧ ∀ g, IsFrobeniusOverPlace x0 g → et g = 1}

def HeckeCharacterSetTrivialAt (l : ℕ) [Fact l.Prime] (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ) :
    Set (Ide ka K →* (PadicAlgCl l)ˣ) :=
  {ch | IsHecke M ch ∧ TrivAt x0 ch ∧ ∀ x, ch x ^ n = 1}

def ArtinReciprocityTrivialAt : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ),
    x0 ∉ M → x0.deg = 1 → 0 < n → (¬ p ∣ n ∨ M = ∅) →
    ∀ et ∈ GaloisCharacterSetTrivialAt l M x0 n, ∃ ch ∈ HeckeCharacterSetTrivialAt l M x0 n, GalOf pi M ch et

def ChebotarevGaloisCharacterUnique : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (et et' : HE.GK K →* (PadicAlgCl l)ˣ), GalOf pi M ch et → GalOf pi M ch et' → et = et'

def HeckeCountLeGaloisTrivialAt : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ),
    x0 ∉ M → x0.deg = 1 → 0 < n → (¬ p ∣ n ∨ M = ∅) →
    (HeckeCharacterSetTrivialAt l M x0 n).Finite ∧
      Nat.card (HeckeCharacterSetTrivialAt l M x0 n) ≤ Nat.card (GaloisCharacterSetTrivialAt l M x0 n)

theorem exists_galoisCharacter_of_count (hR : ArtinReciprocityTrivialAt) (hI : ChebotarevGaloisCharacterUnique) (hC : HeckeCountLeGaloisTrivialAt)
    (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ)
    (hx0 : x0 ∉ M) (hdeg : x0.deg = 1) (hn : 0 < n) (hnp : ¬ p ∣ n ∨ M = ∅)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hch : ch ∈ HeckeCharacterSetTrivialAt l M x0 n) :
    ∃ et ∈ GaloisCharacterSetTrivialAt l M x0 n, GalOf pi M ch et := by
  have hR' := hR l p hp hlp ka K hK pi hpi M x0 n hx0 hdeg hn hnp
  obtain ⟨hfin, hcard⟩ := hC l p hp hlp ka K hK M x0 n hx0 hdeg hn hnp
  have : Finite (HeckeCharacterSetTrivialAt l M x0 n) := hfin.to_subtype
  let f : GaloisCharacterSetTrivialAt l M x0 n → HeckeCharacterSetTrivialAt l M x0 n := fun et =>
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

theorem cFTame_of (hR : ArtinReciprocityTrivialAt) (hI : ChebotarevGaloisCharacterUnique) (hC : HeckeCountLeGaloisTrivialAt) : TameClassFieldExistence := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M x0 ch hx0 hdeg hH hT ⟨n, hn, hpn, hord⟩
  obtain ⟨et, het, hG⟩ := exists_galoisCharacter_of_count hR hI hC l p hp hlp ka K hK pi hpi M x0 n hx0 hdeg hn
    (Or.inl hpn) ch ⟨hH, hT, hord⟩
  exact ⟨et, hG, n, hn, hpn, het.2.2.1⟩

theorem unramifiedPClassFieldExistence_of_count_trivialAt (hR : ArtinReciprocityTrivialAt) (hI : ChebotarevGaloisCharacterUnique) (hC : HeckeCountLeGaloisTrivialAt) : UnramifiedPClassFieldExistence := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi x0 ch hdeg hH hT ⟨k, hk⟩
  obtain ⟨et, -, hG⟩ := exists_galoisCharacter_of_count hR hI hC l p hp hlp ka K hK pi hpi ∅ x0 (p ^ k)
    (by simp) hdeg (pow_pos hp.pos k) (Or.inr rfl) ch ⟨hH, hT, hk⟩
  exact ⟨et, hG⟩

theorem heckeCharacterHasGaloisCharacter_of_count_trivialAt (hR : ArtinReciprocityTrivialAt) (hI : ChebotarevGaloisCharacterUnique) (hC : HeckeCountLeGaloisTrivialAt) : HeckeCharacterHasGaloisCharacter :=
  heckeCharacterHasGaloisCharacter_of_tame_unramified (cFTame_of hR hI hC) (unramifiedPClassFieldExistence_of_count_trivialAt hR hI hC)

end FunctionFieldLFunctionRoots
end G
end PadicSections
