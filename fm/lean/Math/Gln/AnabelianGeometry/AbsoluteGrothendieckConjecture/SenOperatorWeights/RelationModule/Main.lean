import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.LatticeRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.FoxFundamentalFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.RelationSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.RelationEquivariance

namespace AbsoluteGrothendieck.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def isRelationModuleData (X : Ctx p) (V : Subgroup X.F) (h R f : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p])
    (b : Fin R → V.comap X.pr) (D : X.Ph → Fin R → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (q : Fin f → X.Ph) : Prop :=
  IsOpen (V : Set X.F) ∧ Pair p X.ρ V act ab ∧ (∀ v ∈ V, ab v = 0 → ∀ l, IsHom p V l → l v = 0) ∧
    IsFreeProPBasis p (V.comap X.pr) R b ∧
    IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b Fin.elim0 D U ∧
    ∀ y : X.Ph, ∃! k, y * (q k)⁻¹ ∈ V.comap X.pr

def augmentationKillsRelationCokernel : Prop := ∀ (X : Ctx p) (V : Subgroup X.F) (h R f : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p])
    (b : Fin R → V.comap X.pr) (D : X.Ph → Fin R → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (q : Fin f → X.Ph), isRelationModuleData p X V h R f act ab b D U q →
    ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → padicIntMvPowerSeries p h, ∀ l,
      ∑ i, u i * D (q l * SenOperatorDepthTwo.w21_x X.gen * (q l)⁻¹) i = if l = k then th p (ab (X.pr (b r))) - 1 else 0

def relationFibreAtOne : Prop := ∀ (X : Ctx p) (V : Subgroup X.F) (h R f : ℕ) (act : OpenInertiaAction p h) (ab : X.F → Fin h → ℤ_[p])
    (b : Fin R → V.comap X.pr) (D : X.Ph → Fin R → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (q : Fin f → X.Ph), isRelationModuleData p X V h R f act ab b D U q →
    ∀ ψ : Fin R → ℂ_[p], (∀ k, ∑ r, ψ r * GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff
        (D (q k * SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) r)) = 0) ↔ ∃ c, ∀ r, ψ r = form c (ab (X.pr (b r)))

theorem relation_properties_of_cokernel_of_fibre (hU : augmentationKillsRelationCokernel p) (hFib : relationFibreAtOne p) : Rel_Cut p := by
  intro X V hV
  refine ⟨?_, fun h R f act ab b D U q hP hfull hb hF hq => ?_⟩
  · obtain ⟨R, b, hb, -⟩ := exists_freeProPBasis_comap X hV
    exact ⟨R, b, hb⟩
  have hf := card_coset_representatives_comap X V q hq
  have hH : isRelationModuleData p X V h R f act ab b D U q := ⟨hV, hP, hfull, hb, hF, hq⟩
  refine ⟨by rw [hf]; exact rank_freeProPBasis_comap X hV hb, by rw [hf]; exact lattice_rank_open_subgroup X hV hP hfull, hf,
    fox_fundamental_formula_comap X V hP hb hF, foxDerivation_mem_span_relations X V hV hP hF hq, hU X V h R f act ab b D U q hH,
    hFib X V h R f act ab b D U q hH, foxDerivation_relation_equivariant X V hV hP hF⟩

end
end AbsoluteGrothendieck.OpenSubgroupModule.Rel
