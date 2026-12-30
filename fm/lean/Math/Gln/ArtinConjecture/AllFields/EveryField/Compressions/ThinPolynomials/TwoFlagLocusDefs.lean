import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Defs
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

variable (X n b S) in
structure Flags {U : Type} [CommRing U] (x₁ x₂ : PlainUniversalRingEmpty (OO W) D (n + n + 1) →+* U) (G : ℕ → Ideal U) (J 𝔷 : Ideal U) : Prop where
  ribbonData : IsRibbon (x₁ (plainDataHom _ D _ (uT (OO W) D.K (n + n + 1)).w)) G J
  prime : 𝔷.IsPrime
  le : J ≤ 𝔷
  z₁ : 𝔷.comap x₁ = overK (X.B.Z 0 n b S)
  z₂ : 𝔷.comap x₂ = overK (X.B.Z 0 n b S)
  c₁ : ∀ m, X.C _ b m S ≤ (G m).comap x₁
  c₂ : ∀ m, X.C _ (n + 1 + b) m S ≤ (G m).comap x₂
  hecke : (J.comap x₁).comap (plainDataHom _ D _) = RankInduction₂.hecke ((RankInduction₂.split D b n).locus (X.𝔜.pt 0 _) S)
  swap : ∀ r, x₂ (plainDataHom _ D _ r) = x₁ (plainDataHom _ D _ (swapParameters _ D _ r))
  free : ∀ r, FrameFree r → ∃ r', FrameFree r' ∧ x₂ r' = x₁ r
  swaps : ∀ (m) (a₁ a₂ : X.OperatorForm (n + n + 1) S), a₁ 1 ∉ overK (X.B.Z 0 n b S) → a₂ 1 ∉ overK (X.B.Z 0 n b S) →
    (∀ T ∈ X.Z _ S, x₁ (a₁ T) * x₂ (a₂ 1) - x₂ (a₂ T) * x₁ (a₁ 1) ∈ G m) → X.Swaps b m a₁ a₂

end ArtinAllFields.EF.Rat.ThinPolynomials
