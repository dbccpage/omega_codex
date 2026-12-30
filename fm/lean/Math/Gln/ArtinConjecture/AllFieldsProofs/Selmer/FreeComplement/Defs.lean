import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FreeLiftOfSaturation
open ArtinAllFields ArtinAllFields.EF ArtinSoluble Gal IsLocalRing

def wildCl {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) : Subgroup S.LevelClassGroup :=
  Subgroup.closure (⋃ (v : F.Prime) (_ : Wild v), (S.toCl : F.G → S.LevelClassGroup) '' (Dec v : Set F.G))

def Sat {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) : Prop :=
  ∃ (r : ℕ) (q : S.LevelClassGroup →* Multiplicative (Fin r → ℤ_[p])) (s : Multiplicative (Fin r → ℤ_[p]) →* S.LevelClassGroup),
    (∀ z, q (s z) = z) ∧ (∀ c ∈ wildCl S, q c = 1) ∧
    ∀ c, q c = 1 → ∃ t ∈ wildCl S, ∃ u : S.LevelClassGroup, IsOfFinOrder u ∧ c = t * u

end ArtinAllFieldsProofs.FreeLiftOfSaturation
