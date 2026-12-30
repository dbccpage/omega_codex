import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.HeckePoints.Relations
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}

theorem rel₀_summands {k : Type} [Field k] {g : C.𝕋₃ (OO W) D.K →+* k} (dp : S.IsDeep) (h : C.prod ⊥ ⊥ ≤ RingHom.ker g) (l : rel₀ (OO W) n S ≤ RingHom.ker (g.comp (C.in₀ _ _).toRingHom)) :
    rel₀ (OO W) C.k S ≤ RingHom.ker (g.comp (C.in₁ _ _).toRingHom) ∧ rel₀ (OO W) C.k' S ≤ RingHom.ker (g.comp (C.in₂ _ _).toRingHom) :=
  have := Fr.isCNL_ultrapower W; HeckePoints₂.rel₀_parts h l

end ArtinAllFields.EF.RankInduction₂.Purity₃
