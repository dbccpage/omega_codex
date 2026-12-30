import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
import Gln.ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.RamakrishnanLemma

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.SmallHeckeCharacterLemma
open NumberField Filter ArtinGalois.SmallHeckeOperators

def chiAt {K : Type} [Field K] [NumberField K] (Φ : Finset (AutomorphicRepresentationsGL.Hecke K)) (e : AutomorphicRepresentationsGL.Hecke K → ℕ) (w : RamanujanSelberg.Pl K) : ℂ :=
  ∏ χ ∈ Φ, ((χ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (SphericalHeckeElement.ϖ w)) : ℂˣ) : ℂ) ^ e χ

def L1 : Prop :=
  ArtinGalois.VirtualIsobaricSum.SparseVirtualIsobaricSumZero →
  ∀ (K : Type) [Field K] [NumberField K] (P0 : RamanujanSelberg.Form K) (Φ : Finset (AutomorphicRepresentationsGL.Hecke K)) (S : Set (RamanujanSelberg.Pl K))
    (r : ℕ) (ρ : Fin r → RamanujanSelberg.Form K) (s : Fin r → ℂ),
    (∀ χ ∈ Φ, ∃ m : ℕ, 0 < m ∧ ∀ x, χ.χ x ^ m = 1) →
    (∀ᶠ w in cofinite, DegOne w → (∀ χ ∈ Φ, TrivAt χ w) → w ∈ S) →
    (∀ w ∈ S, ∃ (a0 : Multiset ℂ) (a : Fin r → Multiset ℂ), RamanujanSelberg.Sat w P0.φ a0 ∧ (∀ i, RamanujanSelberg.Sat w (ρ i).φ (a i)) ∧
      a0 = ∑ i, (a i).map (· * (RamanujanSelberg.q w : ℂ) ^ (-s i))) →
    r = 1 ∧ ∃ (i : Fin r) (e : AutomorphicRepresentationsGL.Hecke K → ℕ), ∀ᶠ w in cofinite, ∀ a0 a : Multiset ℂ,
      RamanujanSelberg.Sat w P0.φ a0 → RamanujanSelberg.Sat w (ρ i).φ a → a.map (· * (RamanujanSelberg.q w : ℂ) ^ (-s i)) = a0.map (· * chiAt Φ e w)

end ArtinGalois.SmallHeckeCharacterLemma

end
