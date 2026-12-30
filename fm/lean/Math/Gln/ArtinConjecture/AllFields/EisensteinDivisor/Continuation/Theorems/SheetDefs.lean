import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.HeckeFunctions
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
namespace ArtinAllFields.Theory
open ArtinSoluble IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [PComplete p O] (Th : Theory E O)

structure IsSheet {S : F.Lev} {N : ℕ} {B X : Type} [CommRing B] [CommRing X] [IsLocalRing X] (δ : Pt O (S.Tor N) B)
    (φ : B →+* X) : Prop where
  on : Th.IsPointOfSheet (δ.map φ)
  lift : ∀ (R : Type) [CommRing R] [IsLocalRing R] (f : B →+* R), Th.IsPointOfSheet (δ.map f) →
    (maximalIdeal R).comap f ≤ (maximalIdeal X).comap φ → ∃! g : X →+* R, g.comp φ = f

def Persists (𝓛 : Set F.Lev) {n : ℕ} (m : ℕ) :
    ℕ → ∀ (S : F.Lev) (X : Type) [CommRing X] [IsLocalRing X], Pt O (S.Tor (n + 1)) X → X → Prop
  | 0 => fun S _ _ _ x f => f ∈ Th.Adm x .univ ∧ f ∈ (S.GlobalCharacterIdeal O (Fin.last n)).map x ^ m
  | d + 1 => fun S X _ _ x f => Persists 𝓛 m d S X x f ∧ ∀ T ∈ 𝓛, S ≤ T →
    ∀ (X' : Type) [CommRing X'] [IsLocalRing X'] (x' : Pt O (T.Tor (n + 1)) X') (g : X' →+* X),
      Th.IsSheet (.univ O _) x' → IsLocalHom g → T.Unr S (x'.map g) → (x'.map g).pull (S.toTor T _ le_rfl) = x →
      ∃ f', g f' = f ∧ Persists 𝓛 m d T X' x' f'

end ArtinAllFields.Theory
