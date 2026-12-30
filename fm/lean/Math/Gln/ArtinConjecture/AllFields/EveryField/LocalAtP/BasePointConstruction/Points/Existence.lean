import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Evaluation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Solution
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Class
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Substitution
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Symmetry
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem pre_root (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) :
    Pre s A (rootPt O s l h) := by
  refine ⟨fun a n => ?_, fun a n => (root_ev s l h a n).2, fun a n v i => ⟨_, rfl⟩,
    fun a n c k hck => root_sub s l h a n c k hck, fun n hn k e => root_symm s l h n hn k e⟩
  refine ⟨fun u w huw => ?_, (root_ev s l h a n).1, rfl, rfl, ⟨RootBound₂ O s h a n, fun g hg x => ?_,
    fun v g i => rfl⟩, ⟨⟨s.S, l⟩, root_sol s l h a n⟩, fun x y ne c => root_cls s l h a n x y ne c⟩
  · have h1 : MvPowerSeries.constantCoeff (MvPowerSeries.C u : RootPowerSeriesRing O n) =
        MvPowerSeries.constantCoeff (MvPowerSeries.C w : RootPowerSeriesRing O n) := congrArg _ huw
    simpa using h1
  · have h1 : g ∈ D.F := (Subgroup.mem_inf.1 hg).1
    have h2 : g ∈ D.E.E := (Subgroup.mem_inf.1 hg).2
    simp only [rootPt, mkPt, mkR, if_pos h1, if_pos h2, rE, Matrix.of_apply, if_true]
    rfl

end ArtinAllFieldsProofs.GrowthAtP
