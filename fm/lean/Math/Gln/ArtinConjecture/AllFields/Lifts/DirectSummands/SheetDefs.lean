import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.Defs
import Gln.ArtinConjecture.AllFields.Lifts.Deformations.Defs
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands
open ArtinSoluble Iwasawa IsLocalRing CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsLocalRing R]

variable (p) in
def red (x : ArtinAllFields.Pt O Γ R) (𝔞 : Ideal R) : Ideal R := 𝔞 ⊔ Ideal.span {(p : R)} ⊔ (tors O Γ).map x

structure Sheet (δ : S.Tor N →ₜ* Γ) (x : ArtinAllFields.Pt O Γ R) (𝔞 : Ideal R) : Prop where
  cyc : IsCyc S (x.pull δ) 𝔞
  smooth : IsRegularLocalRing (R ⧸ red p x 𝔞)

structure Links (χ : S.Tor (n + 1) → R) (I I₀ : Ideal R) (L L' g : R) : Prop where
  mem : L ∈ maximalIdeal R
  coord : L ∉ I₀ ⊔ maximalIdeal R ^ 2
  coord' : g ∉ I₀ ⊔ Ideal.span {L} ⊔ maximalIdeal R ^ 2
  eq : g = L' ∨ ∃ v τ c, LinkedCharacters.Collides χ (I ⊔ Ideal.span {L}) L' g v τ c
  mem' : L' ∈ maximalIdeal R

end ArtinAllFields.GaloisLifts.DirectSummands
