import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticeSpaceDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx
variable {p N : ℕ} {K L R G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G L]
  (X : Side p K) (T : Set (Pl K)) (Y : Side p L) (S : Set (Pl L)) (i : K →+* L) (σ : G)

structure IsFix (θ₀ : Torus N K →* Equiv.Perm Q₀) (θ : Torus N L →* Equiv.Perm Q) (m : Q₀ → Q) (n : Equiv.Perm Q) : Prop where
  layer : BrauerQuotient.IsLayer X T Y S i σ
  finite : Finite Q
  smooth : Smooth S θ
  emb : IsOver X T θ₀ Y S θ i m
  gal : IsOver Y S θ Y S θ (gal L σ) n
  pow : n ^ p = 1
  inj : Function.Injective m
  fixed : ∀ q, q ∈ Set.range m ↔ n q = q

structure IsRes {D : Type} (χ₀ : Torus N K → D) (χ : Torus N L → D) : Prop where
  smooth : Smooth S χ
  gal : ∀ t, χ (part S ∘ ideleMap (gal L σ) ∘ t) = χ (part S ∘ t)
  res : ∀ t, χ (part S ∘ ideleMap i ∘ t) = χ₀ (part T ∘ t)

abbrev galoisChainAction (n : Equiv.Perm Q) (Φ : OrdinaryCoefficientSystem N L R (Q → R)) : Module.End R Φ.Ch := Φ.map Φ (vertexEmbeddingMap (gal L σ)) (galFn σ (· ∘ n.symm))

abbrev brauerOnChains (m : Q₀ → Q) (Φ : OrdinaryCoefficientSystem N L R (Q → R)) (Φ₀ : OrdinaryCoefficientSystem N K R (Q₀ → R)) : Φ.Ch →ₗ[R] Φ₀.Ch := br Φ Φ₀ (vertexEmbeddingMap i) (pullFn 1 i m)

end ArtinAllFields.SphereSpectrum.SmithTheory
