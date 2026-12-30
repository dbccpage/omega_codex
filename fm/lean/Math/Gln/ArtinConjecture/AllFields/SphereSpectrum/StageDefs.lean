import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinAllFields.Cx Multiplicative
variable {p N : ℕ} {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] (n : ℕ) (X : ∀ k, Side p (K k)) (S : ∀ k, Set (Pl (K k)))
  {E D Q Y : Type} [CommGroup D] [CommGroup Q]

abbrev Cyc (p k : ℕ) : Type := Multiplicative (ZMod (p ^ k))

abbrev Torus (K : Type) [Field K] [NumberField K] (N : ℕ) : Type := Fin N → (Af K)ˣ

structure Stage (ι : ∀ k, E → K k) (g : MulAut Q) (c : ℕ) (τ : ∀ k, Torus (K k) N →* D × Q) (la : ∀ k, (Af (K k))ˣ → Y) where
  [act : ∀ k, MulSemiringAction (Cyc p k) (K k)]
  emb : ∀ k < n, K k →+* K (k + 1)
  galLev : ∀ k ≤ n, IsGalLev (Cyc p k) (X k) (S k)
  layer : ∀ k (h : k < n), BrauerQuotient.IsLayer (X k) (S k) (X (k + 1)) (S (k + 1)) (emb k h) (ofAdd (p ^ k : ℕ) : Cyc p (k + 1))
  emb_gal : ∀ k h (j : ℕ) (x : K k), emb k h ((ofAdd j : Cyc p k) • x) = (ofAdd j : Cyc p (k + 1)) • emb k h x
  ι_gal : ∀ k (σ : Cyc p k) x, σ • ι k x = ι k x
  ι_emb : ∀ k h x, emb k h (ι k x) = ι (k + 1) x
  τ_gal : ∀ k ≤ n, ∀ (j : ℕ) t, τ k (ideleMap (gal (K k) (ofAdd j : Cyc p k)) ∘ t) = ((τ k t).1, (g ^ j) (τ k t).2)
  τ_emb : ∀ k h t, τ (k + 1) (ideleMap (emb k h) ∘ t) = τ k t
  neat : ∀ k ≤ n, ∃ v ∈ S k, ∀ t, t ^ p = 1 → (∃ q, q ^ p ^ c = (τ k t).2) → ∀ i, part {v} (t i) = 1
  ideleFunction_gal_invariant : ∀ k ≤ n, ∀ (σ : Cyc p k) x, la k (ideleMap (gal (K k) σ) x) = la k x
  embedding_compat : ∀ k h x, la (k + 1) (ideleMap (emb k h) x) = la k x

end ArtinAllFields.SphereSpectrum
