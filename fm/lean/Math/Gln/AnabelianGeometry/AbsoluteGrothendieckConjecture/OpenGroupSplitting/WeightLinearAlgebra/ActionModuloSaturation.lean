import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Filtration.CoordinateMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.GaloisAction.SaturationInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def openActionSubstAlgHom {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h :=
  substAlgHom (R := ℤ_[p]) (galoisSubstSeries_hasSubst (openActionMatrixEntry p act) σ)

theorem openActionSubstAlgHom_apply {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    openActionSubstAlgHom p act σ f = openActionSubst p act σ f :=
  galoisSubstRingHom_apply (openActionMatrixEntry p act) σ f

theorem openActionSubst_smul {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (c : ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    openActionSubst p act σ (c • f) = c • openActionSubst p act σ f := by
  rw [← openActionSubstAlgHom_apply, ← openActionSubstAlgHom_apply, map_smul]

theorem action_om_mem_II {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (n : ℕ) (i : Fin h) :
    openActionSubstAlgHom p act σ (om p h n i) ∈ OmegaIdeal p h n := by
  rw [JetGaloisAction.omega_eq_binomialPow_sub_one, map_sub, map_one, openActionSubstAlgHom_apply]
  have e : openActionSubst p act σ (onePlusXPadicPow p i ((p ^ n : ℕ) : ℤ_[p])) =
      th p (fun j => ((p ^ n : ℕ) : ℤ_[p]) * openActionMatrixEntry p act σ i j) :=
    galoisSubst_binomialPower p (openActionMatrixEntry p act) σ i _
  rw [e]
  exact (BinomialCharacter.binomialCharacterProperties_holds p h).2.2.2 n _ fun j => dvd_mul_of_dvd_left (by simp) _

theorem substAction_mem_II_pow {h : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (n a : ℕ) {f : padicIntMvPowerSeries p h}
    (hf : f ∈ OmegaIdeal p h n ^ a) : openActionSubst p act σ f ∈ OmegaIdeal p h n ^ a := by
  have hm : Ideal.map (openActionSubstAlgHom p act σ).toRingHom (OmegaIdeal p h n) ≤ OmegaIdeal p h n := by
    rw [OmegaIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, ⟨i, rfl⟩, rfl⟩
    exact action_om_mem_II p act σ n i
  have h1 : (openActionSubstAlgHom p act σ).toRingHom f ∈
      Ideal.map (openActionSubstAlgHom p act σ).toRingHom (OmegaIdeal p h n ^ a) := Ideal.mem_map_of_mem _ hf
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono hm a h1
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, openActionSubstAlgHom_apply] at h2

theorem conjugationStableSpace_holds₂ : StabilityStep p := by
  classical
  intro h N n j m act U π hπ σ
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (FIL.coordinatesLinearMap p π N)
    (LinearMap.range_eq_top.2 (FIL.fil_surj p π hπ.1))
  have hs' : ∀ y, pc p π (s y) = y := fun y => LinearMap.congr_fun hs y
  let g : (Fin N → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] (Fin N → padicIntMvPowerSeries p h) :=
    { toFun := auxiliaryActionDatum p act U σ
      map_add' := fun x y => by
        unfold auxiliaryActionDatum
        rw [← Matrix.mulVec_add]
        congr 1
        funext r
        simp only [Pi.add_apply, ← openActionSubstAlgHom_apply, map_add]
      map_smul' := fun c x => by
        unfold auxiliaryActionDatum
        rw [RingHom.id_apply, ← Matrix.mulVec_smul]
        congr 1
        funext r
        simp only [Pi.smul_apply, openActionSubst_smul] }
  have hker : ∀ x, pc p π x = 0 → pc p π (g x) = 0 := by
    intro x hx
    funext q
    have h1 : π (g x q.1) = 0 := by
      show π (∑ r, U σ q.1 r * openActionSubst p act σ (x r)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun r _ => FIL.fil_ker p π hπ ?_ _
      obtain ⟨e, he⟩ := (hπ.2.1 (x r)).1 (funext fun a => congrFun hx (r, a))
      exact (hπ.2.1 _).2 ⟨e, by rw [← openActionSubst_smul]; exact substAction_mem_II_pow p act σ n j he⟩
    exact congrFun h1 q.2
  refine ⟨LinearMap.toMatrix' (FIL.coordinatesLinearMap p π N ∘ₗ g ∘ₗ s), fun x => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have h1 := hker (x - s (pc p π x)) (by
    rw [← FIL.coordinatesLinearMap_apply, map_sub, FIL.coordinatesLinearMap_apply, FIL.coordinatesLinearMap_apply, hs', sub_self])
  rw [map_sub, ← FIL.coordinatesLinearMap_apply, map_sub, sub_eq_zero] at h1
  exact h1

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
