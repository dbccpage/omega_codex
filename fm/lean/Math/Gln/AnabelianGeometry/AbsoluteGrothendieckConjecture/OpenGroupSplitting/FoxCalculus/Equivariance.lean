import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.LocallyConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F} {b : Fin R → V}
  {q : Fin m → F} {ab : F → Fin h → ℤ_[p]} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {act : OpenInertiaAction p h}

def foxGenerators (b : Fin R → V) (q : Fin m → F) : Fin (R + m) → F := Fin.append (fun r => (b r : F)) q

open Classical in
def foxCocycleMatrix (hb : IsFreeProPBasis p V R b) (ab : F → Fin h → ℤ_[p]) (W : Subgroup F) (q : Fin m → F)
    (ρ : H0 →* MulAut F) (G : Subgroup (padicInertiaSubgroup p)) (σ : padicInertiaSubgroup p) :
    Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h) :=
  if hσ : σ ∈ H0 ∧ σ ∈ G then Matrix.of fun i j => foxDerivation hb ab W q (ρ ⟨σ, hσ.1⟩ (foxGenerators b q j)) i
  else 1

theorem foxCocycleMatrix_apply (hb : IsFreeProPBasis p V R b) {G : Subgroup (padicInertiaSubgroup p)} (σ : H0)
    (hσ : (σ : padicInertiaSubgroup p) ∈ G) (i j : Fin (R + m)) :
    foxCocycleMatrix hb ab W q ρ G σ i j = foxDerivation hb ab W q (ρ σ (foxGenerators b q j)) i := by
  rw [foxCocycleMatrix, dif_pos ⟨σ.2, hσ⟩]
  rfl

theorem foxDerivation_foxGenerators (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) (j : Fin (R + m)) :
    foxDerivation hb ab W q (foxGenerators b q j) = Pi.single j 1 := by
  refine Fin.addCases (fun r => ?_) (fun k => ?_) j
  · rw [foxGenerators, Fin.append_left, foxDerivation_basis]
  · rw [foxGenerators, Fin.append_right, foxCrossedHom_q_eq_single_natAdd hb hB hab]

theorem foxGenerators_mem (hB : Bas p V W b q) (j : Fin (R + m)) : foxGenerators b q j ∈ W := by
  refine Fin.addCases (fun r => ?_) (fun k => ?_) j
  · rw [foxGenerators, Fin.append_left]; exact hB.1 (b r).2
  · rw [foxGenerators, Fin.append_right]; exact (hB.2.2.1 k).1

theorem eqv_V (hA : AbsoluteGrothendieck.FreeProPHodgeTateWeights.isJointlyContinuousAction p H0 F ρ) (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) (hP : Pair p ρ V act ab) (σ : H0)
    (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {v : F} (hv : v ∈ V) :
    foxDerivation hb ab W q (ρ σ v) = auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q v) := by
  have hρV : ∀ u ∈ V, ρ σ u ∈ V := fun u hu => (hP.2.1 σ hσ u).2 hu
  have hcont : Continuous fun v : V => ρ σ (v : F) :=
    (hA.comp (continuous_const.prodMk continuous_id)).comp continuous_subtype_val
  have hcV : Continuous fun v : V => (⟨ρ σ v, hρV _ v.2⟩ : V) := hcont.subtype_mk _
  have ha : ∀ v w : V, ab (ρ σ ((v * w : V) : F)) = ab (ρ σ v) + ab (ρ σ w) := fun v w => by
    rw [Subgroup.coe_mul, map_mul, abelianCoords_mul hab (hρV _ v.2) (hρV _ w.2)]
  have hal : ∀ k, IsLocallyConstant fun v : V => fun j => PadicInt.toZModPow k (ab (ρ σ v) j) :=
    fun k => isLocallyConstant_pi_fin fun j =>
      ((isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict).comp_continuous hcV
  funext i
  refine crossedMap_ext_of_basis hb ha hal (E1 := fun v : V => foxDerivation hb ab W q (ρ σ v) i)
    (E2 := fun v : V => auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q v) i)
    (fun v w => ?_) (fun v w => ?_) (fun k => ?_) (fun k => ?_) (fun r => ?_) ⟨v, hv⟩
  · show foxDerivation hb ab W q (ρ σ ((v * w : V) : F)) i =
      foxDerivation hb ab W q (ρ σ v) i + th p (ab (ρ σ v)) * foxDerivation hb ab W q (ρ σ w) i
    rw [Subgroup.coe_mul, map_mul, D_crossed hb hB hab (hρV _ v.2) (hB.1 (hρV _ w.2))]
    rfl
  · show auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q ((v * w : V) : F)) i =
      auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q v) i + th p (ab (ρ σ v)) *
        auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q w) i
    rw [Subgroup.coe_mul, D_crossed hb hB hab v.2 (hB.1 w.2), omv_add, omv_smul_semilinear,
      ← binomialMonomial_action_eq_openActionSubst hP σ hσ v.2]
    rfl
  · have e : (fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (foxDerivation hb ab W q (ρ σ v) i)) =
        (fun u : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (paddedFoxDerivation hb ab m (u : F) i)) ∘
          fun v : V => (⟨ρ σ v, hρV _ v.2⟩ : V) := by
      funext v
      rw [Function.comp_apply, D_V hb (hρV _ v.2)]
    rw [e]
    exact (isLocallyConstant_paddedFoxDerivation hb k i).comp_continuous hcV
  · have e : (fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k)
        (auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q v) i)) =
        semilinearReduction act (foxCocycleMatrix hb ab W q ρ act.G) σ k i ∘
          fun v : V => fun l => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (paddedFoxDerivation hb ab m (v : F) l) := by
      funext v
      rw [Function.comp_apply, mk_eq_semilinearReduction, D_V hb v.2]
    rw [e]
    exact (isLocallyConstant_pi_fin fun l => isLocallyConstant_paddedFoxDerivation hb k l).comp _
  · show foxDerivation hb ab W q (ρ σ (b r)) i =
      auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q (b r)) i
    rw [foxDerivation_basis, omv_single_eq_column]
    beta_reduce
    rw [foxCocycleMatrix_apply hb σ hσ, foxGenerators, Fin.append_left]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
