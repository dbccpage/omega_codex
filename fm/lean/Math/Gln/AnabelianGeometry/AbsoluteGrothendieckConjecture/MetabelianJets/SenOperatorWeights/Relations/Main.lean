import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.LatticeRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.FoxFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.Span
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.Equivariance

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def openSubgroupRelationHypotheses (X : SurfaceGroupLiftData p) (V : Subgroup X.F) (h R f : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p])
    (b : Fin R → V.comap X.pr) (D : X.Ph → Fin R → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (q : Fin f → X.Ph) : Prop :=
  IsOpen (V : Set X.F) ∧ Pair p X.ρ V act ab ∧ (∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) ∧
    IsFreeProPBasis p (V.comap X.pr) R b ∧
    IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b Fin.elim0 D U ∧
    ∀ y : X.Ph, ∃! k, y * (q k)⁻¹ ∈ V.comap X.pr

def augmentationAnnihilatesRelationCokernel : Prop := ∀ (X : SurfaceGroupLiftData p) (V : Subgroup X.F) (h R f : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p])
    (b : Fin R → V.comap X.pr) (D : X.Ph → Fin R → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (q : Fin f → X.Ph), openSubgroupRelationHypotheses p X V h R f act ab b D U q →
    ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → padicIntMvPowerSeries p h, ∀ l,
      ∑ i, u i * D (q l * SenOperatorDepthTwo.w21_x X.gen * (q l)⁻¹) i = if l = k then th p (ab (X.pr (b r))) - 1 else 0

def relationModuleFibreAtOne : Prop := ∀ (X : SurfaceGroupLiftData p) (V : Subgroup X.F) (h R f : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p])
    (b : Fin R → V.comap X.pr) (D : X.Ph → Fin R → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (q : Fin f → X.Ph), openSubgroupRelationHypotheses p X V h R f act ab b D U q →
    ∀ ψ : Fin R → ℂ_[p], (∀ k, ∑ r, ψ r * GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff
        (D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) r)) = 0) ↔ ∃ c, ∀ r, ψ r = form c (ab (X.pr (b r)))

theorem relations_of_augmentation_of_fibre (hU : augmentationAnnihilatesRelationCokernel p) (hFib : relationModuleFibreAtOne p) : Rel_Cut p := by
  intro X V hV
  refine ⟨?_, fun h R f act ab b D U q hP hfull hb hF hq => ?_⟩
  · obtain ⟨R, b, hb, -⟩ := exists_isFreeProPBasis_comap_pr X hV
    exact ⟨R, b, hb⟩
  have hf := card_eq_index_of_unique_coset_rep_comap_pr X V q hq
  have hH : openSubgroupRelationHypotheses p X V h R f act ab b D U q := ⟨hV, hP, hfull, hb, hF, hq⟩
  refine ⟨by rw [hf]; exact rank_of_isFreeProPBasis_comap_pr X hV hb, by rw [hf]; exact lattice_rank_eq_genus_index X hV hP hfull, hf,
    fox_fundamental_formula_comap_pr X V hP hb hF, foxDerivation_ker_pr_mem_span_relations X V hV hP hF hq, hU X V h R f act ab b D U q hH,
    hFib X V h R f act ab b D U q hH, action_on_relations_equivariant X V hV hP hF⟩

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
