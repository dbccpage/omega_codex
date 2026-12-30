import Gln.ArtinConjecture.AllFields.SphereSpectrum.StageDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinSoluble Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {L : ℕ → Fld E} (le : ∀ k, L k ≤ L 0) (S : (L 0).Lev) (N n : ℕ)

def layerTorusNorm (k : ℕ) (t : (S.above (le k)).Tor N) : S.Tor N := (S.above (le k)).toTor S N (le k) t ^ p ^ (n - k)

def downCl (k : ℕ) (c : (S.above (le k)).LevelClassGroup) : S.LevelClassGroup := Cl.map (K := (L 0).G) (L := (L k).G) (le k) le_rfl c ^ p ^ (n - k)

structure Tori where
  𝒬 : Type
  [group : CommGroup 𝒬]
  [top : TopologicalSpace 𝒬]
  [finite : IsFiniteZpModule p 𝒬]
  g : MulAut 𝒬
  q : ∀ k, (S.above (le k)).Tor N →ₜ* 𝒬
  c : ℕ
  pow : g ^ p ^ n = 1
  range : ∀ k ≤ n, ∀ x, x ∈ Set.range (q k) ↔ (g ^ p ^ k) x = x
  norm : ∀ k ≤ n, ∀ (h : L n ≤ L k) t, q k ((S.above (le n)).toTor (S.above (le k)) N h t) = Tr.layerNorm p n g k (q n t)
  stages : ∀ (D Q Y E₀ : Type) [CommGroup D] [CommGroup Q] (a : S.Tor N →* D) (b : 𝒬 →* Q) (g' : MulAut Q) (φ : S.LevelClassGroup → Y) (e : E₀ → Qb),
    Function.Surjective b → (∀ x, b (g x) = g' (b x)) → (∀ x, b x = 1 → ∃ y, y ^ p ^ c = x) → (∀ s ∈ E.E, ∀ x, toAbsoluteGalois p s (e x) = e x) →
    ∀ (ι : ∀ m k, E₀ → (L k).StageField m) (τ : ∀ m k, Torus ((L k).StageField m) N →* D × Q) (la : ∀ m k, (ArtinAllFields.Cx.Af ((L k).StageField m))ˣ → Y),
    (∀ m k x, (L k).toAlgebraicClosure m (ι m k x) = e x) →
    (∀ k ≤ n, ∀ t : Fin N → (L k).IdeleSequence, ∀ᶠ m in NatHyperfilter,
      τ m k (t · m) = (a (layerTorusNorm le S N n k fun i => (S.above (le k)).localArtinSymbol (t i)), b (q k fun i => (S.above (le k)).localArtinSymbol (t i)))) →
    (∀ k ≤ n, ∀ x : (L k).IdeleSequence, ∀ᶠ m in NatHyperfilter, la m k (x m) = φ (downCl le S n k ((S.above (le k)).recCl x))) →
    ∀ᶠ m in NatHyperfilter, Nonempty (Stage n (fun k => (L k).side m) (fun k => (S.above (le k)).st m) (ι m) g' c (τ m) (la m))

attribute [instance] Tori.group Tori.top Tori.finite

end ArtinAllFields.SphereSpectrum
