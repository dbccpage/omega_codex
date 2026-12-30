import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ConstantPolynomialDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open scoped Classical
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {𝔱 : ComplexChoices W D} {S : D.K.Lev}
  {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (ν : NumberedSplittingAlgebra (𝔱.fr n S))

abbrev ZetaOperatorFamily.ctx (dp : S.IsDeep) (hS : S.Large) : BlockStep₂.Ctx D.K 𝔷.W₀ := ⟨𝔱.𝔫, 𝔷.𝒪, S, D.f1, hS, dp⟩

omit [Algebra (ArtinSoluble.L.Op.Witt p) W] in
theorem NumberedSplittingAlgebra.not_isUnit_p : ¬ IsUnit (p : ν.Λ) := fun h => IsScal.p_mem (O := W) <| by
  simpa using (h.map ν.disc.choose.symm).map MvPowerSeries.constantCoeff

abbrev ZetaOperatorFamily.rings : BlockStep₂.Rings p 𝔷.W₀ := letI := Algebra.compHom ν.Λ (algebraMap 𝔷.W₀ W); .ofSt _ ν.Λ ν.not_isUnit_p

variable (C) in
def NumberedSplittingAlgebra.orientedCharacters (i : Fin (n + 1)) : S.H →* (Sh.StageRingProduct (Sh.TruncatedStageRing ν.Λ))ˣ := bif C.first then ν.y.st.δ i else (ν.y.st.δ i.rev)⁻¹

structure ZetaOperatorFamily.IsKatz {𝔅 : Type} [Add 𝔅] (s : Bool) (v : (𝔷.zetaAlphabet true S).L → 𝔅) (w : BlockStep₂.Name S → 𝔅) : Prop where
  add : ∀ T m l l', w ⟨T, m, l + l'⟩ = w ⟨T, m, l⟩ + w ⟨T, m, l'⟩
  mass : ∀ T m U g, ∃ h, ∀ l, BlockStep₂.IsCoset U g l → v ⟨((none, s), ⟨T, U, g, 0⟩), h⟩ = w ⟨T, m, l⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
