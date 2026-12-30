import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.Currying
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.ChainRule

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open MvPowerSeries MvPowerSeries.WithPiTopology

noncomputable section

variable {R : Type} [CommRing R]

theorem cc_subst {σ τ : Type} [Fintype σ] (a : σ → MvPowerSeries τ R)
    (h0 : ∀ s : σ, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  letI : UniformSpace R := ⊥
  haveI : DiscreteUniformity R := ⟨rfl⟩
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero h0
  have := hom_ext_cont ((constantCoeff (σ := τ) (R := R)).comp (substAlgHom (R := R) ha).toRingHom)
    (constantCoeff (σ := σ) (R := R))
    (by
      simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact (continuous_constantCoeff R).comp (continuous_subst ha))
    (continuous_constantCoeff R)
    (fun r => by simp)
    (fun s => by simp [subst_X ha, h0 s])
  simpa using congrArg (fun h => h f) this

theorem subst_zero_family_eq_C_constantCoeff {σ τ : Type} [Fintype σ] (f : MvPowerSeries σ R) :
    subst (fun _ : σ => (0 : MvPowerSeries τ R)) f = C (constantCoeff f) := by
  letI : UniformSpace R := ⊥
  haveI : DiscreteUniformity R := ⟨rfl⟩
  have ha : HasSubst (fun _ : σ => (0 : MvPowerSeries τ R)) :=
    hasSubst_of_constantCoeff_zero fun _ => map_zero _
  have := hom_ext_cont (substAlgHom (R := R) ha).toRingHom
    ((C (σ := τ) (R := R)).comp (constantCoeff (σ := σ) (R := R)))
    (by
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
      exact continuous_subst ha)
    (by simp only [RingHom.coe_comp]; exact continuous_C.comp (continuous_constantCoeff R))
    (fun r => by simp)
    (fun s => by simp [subst_X ha])
  simpa using congrArg (fun h => h f) this

theorem subst_subst_X {σ τ υ : Type} [Fintype σ] [Fintype τ] (e : σ → τ)
    (b : τ → MvPowerSeries υ R) (hb : ∀ t : τ, constantCoeff (b t) = 0) (f : MvPowerSeries σ R) :
    subst b (subst (fun s : σ => (X (e s) : MvPowerSeries τ R)) f) = subst (fun s => b (e s)) f := by
  have he : HasSubst (fun s : σ => (X (e s) : MvPowerSeries τ R)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hb' : HasSubst b := hasSubst_of_constantCoeff_zero hb
  rw [subst_comp_subst_apply he hb']
  congr 1
  funext s
  exact subst_X hb' (e s)

theorem pderiv_subst_X {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] (e : σ → τ)
    (he : Function.Injective e) (f : MvPowerSeries σ R) (i : σ) :
    pderiv (R := R) (e i) (subst (fun s : σ => (X (e s) : MvPowerSeries τ R)) f) =
      subst (fun s : σ => (X (e s) : MvPowerSeries τ R)) (pderiv (R := R) i f) := by
  have hX : HasSubst (fun s : σ => (X (e s) : MvPowerSeries τ R)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  rw [AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum hX, Finset.sum_eq_single i]
  · simp [pderiv_X_self]
  · intro j _ hj
    rw [pderiv_X_of_ne (fun h => hj (he h)), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem pderiv_subst_X_out {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] (e : σ → τ)
    (f : MvPowerSeries σ R) (k : τ) (hk : ∀ s : σ, e s ≠ k) :
    pderiv (R := R) k (subst (fun s : σ => (X (e s) : MvPowerSeries τ R)) f) = 0 := by
  have hX : HasSubst (fun s : σ => (X (e s) : MvPowerSeries τ R)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  rw [AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum hX]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [pderiv_X_of_ne (hk j), mul_zero]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
