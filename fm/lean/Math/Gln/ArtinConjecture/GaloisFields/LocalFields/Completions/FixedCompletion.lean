import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.Completions
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part02
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
set_option autoImplicit false
open NumberField
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.lift

theorem fixes_completion_of_fixes_field {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over)
    (σ : (lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb) (hσ : ∀ y : K, σ (ArtinGaloisProofs.e_conj.sig e y) = ArtinGaloisProofs.e_conj.sig e y)
    (t : (lf w).K) : σ (e.b.symm (algebraMap _ _ t)) = e.b.symm (algebraMap _ _ t) := by
  have key : ∀ z ∈ Submodule.span (lf v).K (Set.range (ArtinGaloisProofs.e_conj.sig e)), σ z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact hσ y
    | zero => exact map_zero σ
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul r x _ hx => rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hx]
  exact key _ (ArtinGaloisProofs.e_conj.span_mem e he t)

end ArtinGaloisProofs.lift
