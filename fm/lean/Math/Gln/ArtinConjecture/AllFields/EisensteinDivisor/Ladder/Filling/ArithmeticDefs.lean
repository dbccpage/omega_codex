import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [CommRing R] {n : ℕ} {S : F.Lev}

def globalCharacterAt (x : Pt O (S.Tor (n + 1)) R) (i : Fin (n + 1)) : F.G →* R :=
  ⟨⟨fun g => x.chr (S.glob i (S.toCl g)), by simp⟩, by simp⟩

theorem globalCharacterAt_apply (x : Pt O (S.Tor (n + 1)) R) (i g) : globalCharacterAt x i g = x.chr (S.glob i (S.toCl g)) := rfl

def Adj (i l : Fin (n + 1)) : Prop := i.1 + 1 = l.1 ∨ l.1 + 1 = i.1

def sd (v : F.Prime) : Bool := if Wild v then up v else true

structure IsSel (A : Type) [CommRing A] [Algebra A R] (x : Pt O (S.Tor (n + 1)) R) (i l : Fin (n + 1)) (b : F.G → R) : Prop where
  ext : IsExt (globalCharacterAt x i) (globalCharacterAt x l) b
  cont : IsCont A b
  unr : ∀ g ∈ inertiaOff F.G S.set, b g = 0
  split : ∀ v, Wild v → Out (up v) i l → ∃ c, ∀ g ∈ Dec v, b g = c * (globalCharacterAt x i g - globalCharacterAt x l g)

end ArtinAllFields.EisensteinLadder.FlagFilling
