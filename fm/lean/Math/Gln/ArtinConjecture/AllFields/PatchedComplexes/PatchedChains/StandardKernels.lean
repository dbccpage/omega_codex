import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.Hypotheses
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

variable (E) in
theorem exists_std (odd : p ≠ 2) : ∃ (W : Type) (_ : CommRing W) (_ : Algebra ℤ_[p] W) (_ : IsCoef p W) (κ : KroneckerClassFamily E W), Nonempty κ.Std :=
  ⟨_, _, Zeta.ZetaKatzMeasure.wittAlg, Zeta.ZetaKatzMeasure.witt_coef, Zeta.ZetaKatzMeasure.exists_kroneckerClassFamily E odd⟩

theorem real_katz_zeta (s : κ.Std) (h : S.Ample) : Associated ((real κ).katz S) (mapCoeff S.LevelClassGroup (padicIntHom p (OO W)) S.zeta) :=
  Zeta.ZetaKatzMeasure.katz_zeta S Zeta.ZetaKatzMeasure.inputs s

end ArtinAllFields.Pat
