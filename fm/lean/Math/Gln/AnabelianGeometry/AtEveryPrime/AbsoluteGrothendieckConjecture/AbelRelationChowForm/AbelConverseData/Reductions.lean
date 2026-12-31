import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Reductions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ClassPermutation.GaloisPermutation

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.GaussFields.OneFormCoordinates Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_perm_classes_of_ov_atEveryPrime (hC : InCAtEveryPrime p) (z : PtAtEveryPrime M) (U : Subgroup (padicInertiaSubgroup p)) (hU : z.Grp U)
    (hm : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x)
    (XX : Finset z.G.CC) (hXX : z.Reps XX) (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p) (hu : u ∈ U) (hσ : z.G.IsIsometricAutomorphismOver σ u) :
    ∃ π : Equiv.Perm XX, ∀ x, z.m (π x) = z.m x ∧ ∀ j k, σ (z.E x j k) = z.E (π x) j k := by
  exact AbsoluteGrothendieck.PointsSpecialisationsForms.Lx.exists_perm_multiplicity_eq_apply_E_atEveryPrime hC z U hU hm XX hXX σ u hu hσ

theorem exists_genOver_class_coordinates_mem_atEveryPrime (hC : InCAtEveryPrime p) (z : PtAtEveryPrime M) (XX : Finset z.G.CC) (hXX : z.Reps XX) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
      ∀ x ∈ XX, ∀ j k, z.E x j k ∈ L := by
  exact AbsoluteGrothendieck.PointsSpecialisationsForms.Lx.exists_genOver_E_mem_of_reps_atEveryPrime hC z XX hXX

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
