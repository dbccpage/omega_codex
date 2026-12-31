import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Cancellation.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaPoles
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem mem_span (𝔷 : ZetaOperatorFamily 𝔱) (dp : S.IsDeep) (hS : S.Large) (hb : b + 2 * D.b ≤ n) (σ : Scal n S 𝔱) {l} (ok : 𝔷.Ok true S l)
    (g : 𝕋 (OO W) D.K n →+* R) (un : IsUnit (p : R)) (𝒢 : Set ((𝔱.fr n S).Ops 𝔱.𝔫)) (h : ∀ U a k, ∃ G ∈ 𝒢, σ.Times 𝔷 l.1 ⟨l.2.S, U, a, k⟩ G) :
    onTop b g (𝔷.op n S l) ∈ Submodule.span R (onTop b g '' 𝒢) := RigidityCancellation.mem_span dp σ ok g un 𝒢 h

end ArtinAllFields.EF.Rat.CompressionRigidity
