import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SheetModuleAgreement
open CategoryTheory ArtinAllFields ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev ArtinAllFields.CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N k : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] (Pa : Patched E O) (z : List (S.LevelClassGroup → S.𝔸 O k)) {e e' : ℕ → Bool}

theorem lowVal_congr (hk : S.ends e k = S.ends e' k) {δ : S.Tor k →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R} {l : S.LevelClassGroup → Iwasawa O Γ} {r : R} :
    Pa.LowVal z e δ y l r ↔ Pa.LowVal z e' δ y l r := by
  unfold Patched.LowVal Patched.on
  rw [hk]

theorem isL_congr (hk : S.ends e k = S.ends e' k) {δ : S.Tor N →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R} {i : Fin N} {μ : Iwasawa R S.LevelClassGroup} :
    Pa.IsThetaZetaMeasure z e δ y i μ ↔ Pa.IsThetaZetaMeasure z e' δ y i μ :=
  forall₂_congr fun _ _ => lowVal_congr Pa z hk

variable [IsLocalRing R] {δ : S.Tor N →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R}

theorem isMoveWord_congr (hk : S.ends e k = S.ends e' k) {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} :
    Pa.IsMoveWord z e δ y w ↔ Pa.IsMoveWord z e' δ y w := by
  constructor
  all_goals
    rintro ⟨a, b, ls, h1, h2⟩
    refine ⟨a, b, ls, fun l hl => ⟨(h1 l hl).1, fun h => (h1 l hl).2 ?_⟩, h2⟩
  exacts [(lowVal_congr Pa z hk).2 h, (lowVal_congr Pa z hk).1 h]

theorem movedIdeal_congr_ends (hk : S.ends e k = S.ends e' k) (hN : S.ends e N = S.ends e' N) :
    Pa.movedModuleIdeal z e δ y = Pa.movedModuleIdeal z e' δ y := by
  refine congrArg (fun P : Ideal R → Prop => Classical.epsilon P) (funext fun I => propext (forall_congr' fun w => ?_))
  rw [isMoveWord_congr Pa z hk]
  refine imp_congr Iff.rfl ?_
  unfold Patched.onSeq Patched.on
  rw [hN]

end ArtinAllFieldsProofs.SheetModuleAgreement
