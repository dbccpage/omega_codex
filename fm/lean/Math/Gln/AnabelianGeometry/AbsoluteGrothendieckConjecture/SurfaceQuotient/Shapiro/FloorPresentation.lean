import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.Inversion

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F} {W : Subgroup F}

theorem sh_pres (L : SurfaceTowerFloor p ρ W) : ProPSurfaceGroupDuality.Pres p L.s := by
  have hS := L.sys
  refine ⟨by simpa [ProPSurfaceGroupDuality.surfaceRelator₄] using hS.2.1, fun P _ _ hP σ hσ => ?_⟩
  obtain ⟨t, ht, hu⟩ := hS.2.2 P hP (fun i => σ (ProPSurfaceGroupDuality.ga i)) (fun i => σ (ProPSurfaceGroupDuality.gb i))
    (by simpa [ProPSurfaceGroupDuality.surfaceRelator₄] using hσ)
  refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ProPSurfaceGroupDuality.ga i), fun i => ht'.2 (ProPSurfaceGroupDuality.gb i)⟩⟩
  rintro (i | i | c)
  · exact ht.2.1 i
  · exact ht.2.2 i
  · exact c.elim0

theorem sh_th_cont {T : Type} [TopologicalSpace T] {h : ℕ} (z : T → Fin h → ℤ_[p]) (hz : Continuous z) :
    Continuous fun t => th p (z t) := by
  refine continuous_pi fun I => ?_
  have key := ((DeterminantFactorization.substitutionJointContinuity_holds p T Set.univ 1 h).1 (fun t => fun _ : Fin 1 => z t) (fun _ => DeterminantFactorization.grp p ![1])
    (fun a b => ((continuous_apply b).comp hz).continuousOn) (fun _ => continuousOn_const) I)
  rw [← continuousOn_univ]
  refine key.congr fun t _ => ?_
  have e := ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => z t)).2.1 ![1]
  have e2 : Matrix.vecMul ![(1 : ℤ_[p])] (fun _ : Fin 1 => z t) = z t := by
    funext j
    simp [Matrix.vecMul, dotProduct]
  rw [e2] at e
  exact congrArg (MvPowerSeries.coeff I) e.symm

theorem sh_psi_cont (L : SurfaceTowerFloor p ρ W) : Continuous fun y : W => (L.ψ y : padicIntMvPowerSeries p L.h) := by
  have e : (fun y : W => (L.ψ y : padicIntMvPowerSeries p L.h)) = fun y : W => th p (L.ab y) := funext fun y => L.ψ_eq y
  rw [e]
  exact sh_th_cont _ (continuous_pi fun i => (L.hom i).1.domRestrict)

theorem sh_psi_inv (L : SurfaceTowerFloor p ρ W) (y : W) : (L.ψ y⁻¹ : padicIntMvPowerSeries p L.h) = th p (-L.ab y) := by
  rw [map_inv]
  refine (Units.eq_inv_of_mul_eq_one_left ?_).symm
  rw [L.ψ_eq, sh_th_neg]

theorem sh_psi_one (L : SurfaceTowerFloor p ρ W) {y : W} (hy : L.ab y = 0) : L.ψ y = 1 :=
  Units.ext (by rw [L.ψ_eq, hy, sh_th_zero, Units.val_one])

theorem cocycle_inv_eq_dotProduct_chain (L : SurfaceTowerFloor p ρ W) {y : W} {k : L.P} (hk : L.IsCrossedHomChain y k) (φ : W → padicIntMvPowerSeries p L.h)
    (hφ : ProPSurfaceGroupDuality.IsCoc L.ψ⁻¹ φ) : φ y = (φ ∘ L.s) ⬝ᵥ fun j => UniformWeightSurfaceGroups.inv p L.h (k j) := by
  obtain ⟨ι, h1, h2, h3, h4⟩ := sh_iota (p := p) L.h
  have hc : ProPSurfaceGroupDuality.IsCoc L.ψ (ι ∘ φ) := ⟨h2.comp hφ.1, fun v w => by
    rw [Function.comp_apply, hφ.2, map_add, map_mul, MonoidHom.inv_apply, ← map_inv, sh_psi_inv, h4, neg_neg,
      L.ψ_eq]
    rfl⟩
  have e := congrArg ι (hk _ hc)
  rw [Function.comp_apply, h3, dotProduct, map_sum] at e
  rw [e, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul, Function.comp_apply, Function.comp_apply, h3, h1, Function.comp_apply]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
