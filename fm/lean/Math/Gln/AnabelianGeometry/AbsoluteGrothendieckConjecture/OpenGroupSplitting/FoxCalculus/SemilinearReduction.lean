import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixCongruence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedMapUniqueness

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h N : ℕ}

theorem openActionSubst_eq_galoisSubstRingHom (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) :
    (openActionSubst p act σ : padicIntMvPowerSeries p h → padicIntMvPowerSeries p h) = galoisSubstRingHom (openActionMatrix act) σ := by
  funext f
  rw [galoisSubstRingHom_apply]
  rfl

theorem openActionSubst_add (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f g : padicIntMvPowerSeries p h) :
    openActionSubst p act σ (f + g) = openActionSubst p act σ f + openActionSubst p act σ g := by
  rw [openActionSubst_eq_galoisSubstRingHom]; exact map_add _ _ _

theorem openActionSubst_map_mul (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f g : padicIntMvPowerSeries p h) :
    openActionSubst p act σ (f * g) = openActionSubst p act σ f * openActionSubst p act σ g := by
  rw [openActionSubst_eq_galoisSubstRingHom]; exact map_mul _ _ _

theorem openActionSubst_map_one (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : openActionSubst p act σ 1 = 1 := by
  rw [openActionSubst_eq_galoisSubstRingHom]; exact map_one _

theorem openActionSubst_map_zero (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : openActionSubst p act σ 0 = 0 := by
  rw [openActionSubst_eq_galoisSubstRingHom]; exact map_zero _

theorem openActionSubst_mem_pow (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (k : ℕ) {f : padicIntMvPowerSeries p h}
    (hf : f ∈ padicSeriesMaximalIdeal p h ^ k) : openActionSubst p act σ f ∈ padicSeriesMaximalIdeal p h ^ k := by
  rw [openActionSubst_eq_galoisSubst]; exact galoisSubst_mem_maximalIdeal_pow p _ σ k hf

theorem omv_add (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (x y : Fin N → padicIntMvPowerSeries p h) :
    auxiliaryActionDatum p act U σ (x + y) = auxiliaryActionDatum p act U σ x + auxiliaryActionDatum p act U σ y := by
  unfold auxiliaryActionDatum
  rw [← Matrix.mulVec_add]
  congr 1
  funext r
  exact openActionSubst_add act σ _ _

theorem omv_smul_semilinear (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (c : padicIntMvPowerSeries p h) (x : Fin N → padicIntMvPowerSeries p h) :
    auxiliaryActionDatum p act U σ (c • x) = openActionSubst p act σ c • auxiliaryActionDatum p act U σ x := by
  unfold auxiliaryActionDatum
  rw [← Matrix.mulVec_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, openActionSubst_map_mul]

theorem omv_single_eq_column (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (j : Fin N) : auxiliaryActionDatum p act U σ (Pi.single j 1) = fun i => U σ i j := by
  unfold auxiliaryActionDatum
  have e : (fun r => openActionSubst p act σ ((Pi.single j (1 : padicIntMvPowerSeries p h) : Fin N → padicIntMvPowerSeries p h) r)) =
      Pi.single j 1 := by
    funext r
    rcases eq_or_ne r j with rfl | hr
    · simp [openActionSubst_map_one]
    · simp [Pi.single_eq_of_ne hr, openActionSubst_map_zero]
  rw [e]
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

def semilinearReduction (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (k : ℕ) (i : Fin N) (c : Fin N → truncatedSeriesRing p h k) : truncatedSeriesRing p h k :=
  ∑ l, Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (U σ i l) *
    Ideal.quotientMap (padicSeriesMaximalIdeal p h ^ k) (galoisSubstRingHom (openActionMatrix act) σ)
      (fun f hf => by rw [Ideal.mem_comap, galoisSubstRingHom_apply]; exact galoisSubst_mem_maximalIdeal_pow p _ σ k hf) (c l)

theorem mk_eq_semilinearReduction (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (k : ℕ) (i : Fin N) (x : Fin N → padicIntMvPowerSeries p h) :
    Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (auxiliaryActionDatum p act U σ x i) =
      semilinearReduction act U σ k i fun l => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (x l) := by
  unfold auxiliaryActionDatum semilinearReduction
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Ideal.quotientMap_mk, openActionSubst_eq_galoisSubstRingHom]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
