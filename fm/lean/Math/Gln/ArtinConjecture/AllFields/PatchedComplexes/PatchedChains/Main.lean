import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Basic
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.RankOne
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Framing
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Level
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Transposition
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Bruhat
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Conjugation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.StandardKernels
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem real_imports (s : κ.Std) : (real κ).Imports where
  ample {F S} h Γ _ _ _ := by
    refine ⟨fun δ 𝒮 => real_basic κ δ 𝒮 h, ?_, fun δ par e => ?_, real_level κ, real_swap κ, real_bruhat κ, real_conj κ s⟩
    · exact real_one κ h
    · obtain ⟨B⟩ : Nonempty (UBasis S) := exists_uBasis h
      refine real_framed κ B δ e ?_
      exact B.isStage h par
  ample_mem _ := real_katz_mem κ
  ample_zeta h := real_katz_zeta κ s h

variable (E) in
theorem exists_imports (odd : p ≠ 2) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra ℤ_[p] W) (_ : IsCoef p W) (κ : KroneckerClassFamily E W) (_ : κ.Std), (real κ).Imports :=
  let ⟨W, _, _, _, κ, ⟨s⟩⟩ := exists_std E odd
  ⟨W, _, _, ‹_›, κ, s, real_imports κ s⟩

end ArtinAllFields.Pat
