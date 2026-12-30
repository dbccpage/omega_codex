import Gln.ArtinConjecture.AllFields.SphereSpectrum.ToriDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinSoluble Fld Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {L : ℕ → Fld E} (le : ∀ k, L k ≤ L 0) (S : (L 0).Lev) (N n : ℕ)

structure Letters where
  φ : S.LevelClassGroup → Fin N → ZMod p × S.Tor N
  l : ∀ k, (S.above (le k)).LevelClassGroup → Fin N → ZMod p × (S.above (le k)).Tor N
  cont : ∀ k, Continuous (l k)
  down : ∀ k ≤ n, ∀ c j, φ (downCl le S n k c) j = ((l k c j).1, layerTorusNorm le S N n k (l k c j).2)

variable {le S N n} in
def Letters.word (W : Letters le S N n) (O : Type) [CommRing O] (k : ℕ) : List ((S.above (le k)).LevelClassGroup → (S.above (le k)).𝔸 O N) :=
  .ofFn fun j c => (W.l k c j).1.val • of O (W.l k c j).2

end ArtinAllFields.SphereSpectrum
