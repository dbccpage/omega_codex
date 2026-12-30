import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.CohenMacaulayCoefficients
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.StageComparison

namespace ArtinSoluble.R.Slice.LagrangianModules
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] (C : X.LagrangianModules) (K : D.Cover X.toSliceRing 5)
  (ℭ : Type) [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ]

theorem allRed : ModelComparison₂.AllRed C.bundles C.relabel := ⟨fun o _ _ hB h => by
  cases o <;> exact (C.reduced hB.isAnticyclotomic (.inl hB.clean) h).un_mem_lattice_iff _⟩

theorem glue_models : Glue.Family.Models (F := D.frame X.n C.relabel.lam) (C.glue K) ℭ :=
  C.allRed.models (ModelComparison₂.nonempty_small X).some ℭ (Big.base ℭ K).deep

theorem glue_truth : Nonempty (Tri.Truth ((D.frame X.n C.relabel.lam).stages (K.probing X.n))
    ((maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ ℭ)) ((C.glue K).tri (.hat _ K.lift ℭ))) :=
  ModelComparison₂.Inputs.truth (j := C.relabel) (π := Glue.Coeff.red _ K.lift ℭ) ⟨C.allRed, Big.base ℭ K, le_rfl,
    (C.glue_hyp K C.relabel.lam).isRed (Big.ringHyp D X.toSliceRing ℭ) (C.glue_models K ℭ) none,
    (C.glue_hyp K C.relabel.lam).isRedY (Big.ringHyp D X.toSliceRing ℭ) (C.glue_models K ℭ)⟩ (ModelComparison₂.nonempty_small X).some
    fun t => (C.glue_hyp K C.relabel.lam).isRed (Big.ringHyp D X.toSliceRing ℭ) (C.glue_models K ℭ) (some t)

end ArtinSoluble.R.Slice.LagrangianModules
