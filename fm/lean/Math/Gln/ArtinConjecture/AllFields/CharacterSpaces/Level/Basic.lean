import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Main
namespace ArtinAllFields.Theory
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R'] [IsLocalRing R]

def Raises (Th : Theory E O) (S T : F.Lev) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃R : Type⦄ [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor (n + 2)) R), T.Near x → T.Unr S x →
    ∀ x₀, x₀ = x.pull (S.toTor T _ le_rfl) → Th.IsPointOfSheet x₀ → T.IsRegularPt x.centre → S.IsRegularPt x₀.centre →
    (∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      Th.hecke x₀ (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (T.emb i (T.loc w φ)) : R) * Polynomial.X)) →
    Th.T x = ⊥ ∧ ∀ w ∉ T, Th.hecke x (F.prime w) = Th.hecke x₀ (F.prime w)

theorem Raises.lowers {Th : Theory E O} (h : Th.Raises S T) (PS : Th.UpTo S) (PT : Th.UpTo T) (le : S ≤ T)
    (x : Pt O (T.Tor (n + 1)) R) (hx : T.Near x) (hu : T.Unr S x) (x₀) (e : x₀ = x.pull (S.toTor T _ le_rfl)) (h₀ : S.Near x₀)
    (reg : T.IsRegularPt x.centre) (reg₀ : S.IsRegularPt x₀.centre) : Th.Lowers x x₀ := by
  subst e
  have c := Sheet.LevelChange₄.centre_unr PS.hasSplitArtinAndInjectiveUnits₂ le hx.seed.eis_le hu
  obtain ⟨B, X, _, _, _, _, y, π, z, U⟩ := Sheet.LevelChange₄.exists_univ PS PT le (𝔰 := (Sheet.LevelChange₄.dn S x).centre) h₀.seed (c ▸ hx.seed)
  refine U.lowers ?_ hx hu rfl
  cases n with
  | zero => exact U.raise.one PS PT le U.near
  | succ n =>
    exact (h z U.near U.raise.unr (Sheet.LevelChange₄.dn S z) rfl U.raise.low (by rwa [U.centre_up, ← c]) (by rw [U.centre]; exact reg₀)
      U.raise.roots).imp_left (U.on_of_T reg₀)

end ArtinAllFields.Theory
