import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientModule.CrossedHomomorphismBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h r : ℕ}
variable {F Q : Type} [Group F] [TopologicalSpace F] [Group Q] {V : Subgroup F}
  {ab : F → Fin h → ℤ_[p]} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {act : OpenInertiaAction p h}

theorem crossedHom_basis_action_eq_sum (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ V act ab) {f : F →* Q} {e : Fin r → V}
    (hb : homsDeterminedByGenerators p f V e) (h0 : ∀ v, f v = 1 → ab v = 0) {ξ : Fin r → F → padicIntMvPowerSeries p h}
    (hξ : ∀ j, isCrossedHomKillingKer f V ab (ξ j)) (hξe : ∀ j l, ξ j (e l) = if j = l then 1 else 0) (σ : H0)
    (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) (hK : ∀ v, f v = 1 → f (ρ σ v) = 1) (j : Fin r) {y : F} (hy : y ∈ V) :
    ξ j (ρ σ y) = ∑ l, ξ j (ρ σ (e l)) * openActionSubst p act σ (ξ l y) := by
  have hρV : ∀ u ∈ V, ρ σ u ∈ V := fun u hu => (hP.2.1 σ hσ u).2 hu
  have hc0 : Continuous fun v : F => ρ σ v := hA.comp (continuous_const.prodMk continuous_id)
  have hcV : Continuous fun v : V => (⟨ρ σ v, hρV _ v.2⟩ : V) := (hc0.comp continuous_subtype_val).subtype_mk _
  rw [openActionSubst_eq_galoisSubstRingHom]
  refine crossedHom_eq_sum_basis₂ (ab' := fun v => ab (ρ σ v)) (E := fun v => ξ j (ρ σ v)) hb
    (fun i => ⟨(hP.2.2.1 i).1.comp hc0.continuousOn hρV, fun x hx y hy => ?_⟩) (fun v hv => h0 _ (hK v hv))
    hξ hξe _ (fun k g hg => ?_) (fun v hv => ?_)
    ⟨fun v hv y hy => ?_, fun k => ((hξ j).2.1 k).comp_continuous hcV, fun v hv => (hξ j).2.2 _ (hK v hv)⟩ hy
  · beta_reduce
    rw [map_mul]
    exact (hP.2.2.1 i).2 _ (hρV x hx) _ (hρV y hy)
  · rw [← openActionSubst_eq_galoisSubstRingHom]
    exact openActionSubst_mem_pow act _ k hg
  · rw [← openActionSubst_eq_galoisSubstRingHom]
    exact binomialMonomial_action_eq_openActionSubst hP σ hσ hv
  · beta_reduce
    rw [map_mul]
    exact (hξ j).1 _ (hρV v hv) _ (hρV y hy)

theorem exists_quotient_module_action [IsTopologicalGroup F] (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ V act ab) {f : F →* Q}
    {e : Fin r → V} (hb : homsDeterminedByGenerators p f V e) (h0 : ∀ v, f v = 1 → ab v = 0) {ξ : Fin r → F → padicIntMvPowerSeries p h}
    (hξ : ∀ j, isCrossedHomKillingKer f V ab (ξ j)) (hξe : ∀ j l, ξ j (e l) = if j = l then 1 else 0)
    (hK : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ v, f v = 1 → f (ρ σ v) = 1) :
    ∃ U : padicInertiaSubgroup p → Matrix (Fin r) (Fin r) (padicIntMvPowerSeries p h), IsContinuousMatrixCocycle p act U ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ j, ∀ y ∈ V,
        ξ j (ρ σ y) = ∑ l, U σ j l * openActionSubst p act σ (ξ l y) := by
  classical
  let U : padicInertiaSubgroup p → Matrix (Fin r) (Fin r) (padicIntMvPowerSeries p h) := fun σ =>
    if hσ : σ ∈ H0 then Matrix.of fun j l => ξ j (ρ ⟨σ, hσ⟩ (e l)) else 1
  have hU : ∀ (σ : H0) j l, U σ j l = ξ j (ρ σ (e l)) := fun σ j l => by
    simp only [U, dif_pos σ.2, Matrix.of_apply]
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_mono hP.1 act.G_open
  refine ⟨U, ⟨Matrix.ext fun i j => ?_, fun σ hσ τ hτ => Matrix.ext fun i j => ?_, fun k => ?_⟩,
    fun σ hσ j y hy => ?_⟩
  · refine (hU 1 i j).trans ?_
    rw [map_one, MulAut.one_apply, hξe, Matrix.one_apply]
  · refine (hU (⟨σ, hP.1 hσ⟩ * ⟨τ, hP.1 hτ⟩) i j).trans ?_
    rw [map_mul, MulAut.mul_apply, crossedHom_basis_action_eq_sum hA hP hb h0 hξ hξe ⟨σ, hP.1 hσ⟩ hσ (hK _ hσ) i
      ((hP.2.1 ⟨τ, hP.1 hτ⟩ hτ _).2 (e j).2), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.map_apply, hU ⟨σ, hP.1 hσ⟩, hU ⟨τ, hP.1 hτ⟩]
  · have key : ∀ i j, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ act.G → U σ i j -
        (1 : Matrix (Fin r) (Fin r) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k := by
      intro i j
      obtain ⟨O, hO, hyO, hc⟩ := exists_open_eq_of_isLocallyConstant ((hξ i).2.1 k) (e j)
      have hcont : Continuous fun σ : H0 => ρ σ (e j) := hA.comp (continuous_id.prodMk continuous_const)
      have hT := hH0.isOpenMap_subtype_val _ (hO.preimage hcont)
      have h1 : (1 : padicInertiaSubgroup p) ∈ Subtype.val '' ((fun σ : H0 => ρ σ (e j)) ⁻¹' O) :=
        ⟨1, by
          show ρ 1 (e j) ∈ O
          rw [map_one, MulAut.one_apply]
          exact hyO, rfl⟩
      filter_upwards [hT.mem_nhds h1] with σ hσT hσG
      obtain ⟨σ', hσ'S, rfl⟩ := hσT
      rw [hU, Matrix.one_apply, ← hξe, ← Ideal.Quotient.eq]
      exact hc ⟨ρ σ' (e j), (hP.2.1 σ' hσG _).2 (e j).2⟩ hσ'S
    exact (eventually_all.2 fun i => eventually_all.2 fun j => key i j).mono fun σ h hG i j => h i j hG
  · simp only [hU]
    exact crossedHom_basis_action_eq_sum hA hP hb h0 hξ hξe σ hσ (hK σ hσ) j hy

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
