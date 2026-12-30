import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.Setting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.OneFormCoordinates.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.TrivialGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.AbelRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.StabilizingOpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.ArithmeticGaussField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.ExtensionDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.RankOneRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ClassPermutation.GaloisPermutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ClassPermutation.SplittingField

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.GaussFields.OneFormCoordinates Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : Mod X}

theorem exists_perm_classes_of_ov (hC : InC p) (z : Pt M) (U : Subgroup (padicInertiaSubgroup p)) (hU : z.Grp U)
    (hm : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x)
    (XX : Finset z.G.CC) (hXX : z.Reps XX) (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p) (hu : u ∈ U) (hσ : z.G.IsIsometricAutomorphismOver σ u) :
    ∃ π : Equiv.Perm XX, ∀ x, z.m (π x) = z.m x ∧ ∀ j k, σ (z.E x j k) = z.E (π x) j k := by
  exact AbsoluteGrothendieck.PointsSpecialisationsForms.Lx.exists_perm_multiplicity_eq_apply_E hC z U hU hm XX hXX σ u hu hσ

theorem exists_galois_extension_of_permuted_finset {CC : Type} [Field CC] [CharZero CC] (F0 : Type) [Field F0] (ι : F0 →+* CC) (T : Finset CC)
    (Γ : Subgroup (RingAut CC)) (hT : ∀ σ ∈ Γ, ∀ t ∈ T, σ t ∈ T) (hι : ∀ σ ∈ Γ, ∀ f, σ (ι f) = ι f)
    (hfix : ∀ c, (∀ σ ∈ Γ, σ c = c) → c ∈ Set.range ι) :
    ∃ (HH : Type) (_ : Field HH) (_ : Algebra F0 HH) (_ : FiniteDimensional F0 HH) (_ : IsGalois F0 HH)
      (j : HH →+* CC), (∀ f, j (algebraMap F0 HH f) = ι f) ∧ (∀ t ∈ T, ∃ a, j a = t) ∧
      (∀ a, j a ∈ Subfield.closure (Set.range ι ∪ (T : Set CC))) ∧
      ∀ s : HH ≃ₐ[F0] HH, ∃ σ ∈ Γ, ∀ a, j (s a) = σ (j a) := by
  exact AbsoluteGrothendieck.PointsSpecialisationsForms.Lx.exists_splitting_field_of_permuted_finset F0 ι T Γ hT hι hfix

theorem exists_genOver_class_coordinates_mem (hC : InC p) (z : Pt M) (XX : Finset z.G.CC) (hXX : z.Reps XX) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
      ∀ x ∈ XX, ∀ j k, z.E x j k ∈ L := by
  exact AbsoluteGrothendieck.PointsSpecialisationsForms.Lx.exists_genOver_E_mem_of_reps hC z XX hXX

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
