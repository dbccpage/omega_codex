import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.ChainExistence

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem surfaceRelator_comp_monoidHom {G H : Type} [Group G] [Group H] (f : G →* H) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → G) :
    ProPSurfaceGroupDuality.surfaceRelator₄ (f ∘ s) = f (ProPSurfaceGroupDuality.surfaceRelator₄ s) := by
  simp only [ProPSurfaceGroupDuality.surfaceRelator₄, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

theorem re_th_inv {h : ℕ} (a : Fin h → ℤ_[p]) : th p a * th p (-a) = 1 := by
  rw [ChainComplexLemmas.ap_th_grp, ChainComplexLemmas.ap_th_grp, ← ((DeterminantFactorization.w64_GR p) h).2.1, add_neg_cancel, ((DeterminantFactorization.w64_GR p) h).1]

theorem re_lin_sub {h : ℕ} (f f' : padicIntMvPowerSeries p h) : DeterminantFactorization.lin p (f - f') = DeterminantFactorization.lin p f - DeterminantFactorization.lin p f' := by
  funext i; simp [DeterminantFactorization.lin, map_sub]

theorem re_lin_sum {h : ℕ} {ι : Type} (S : Finset ι) (f : ι → padicIntMvPowerSeries p h) :
    DeterminantFactorization.lin p (∑ r ∈ S, f r) = ∑ r ∈ S, DeterminantFactorization.lin p (f r) := by
  funext i; simp [DeterminantFactorization.lin, map_sum]

theorem re_lin_one {h : ℕ} : DeterminantFactorization.lin p (1 : padicIntMvPowerSeries p h) = 0 := by
  funext i; simp [DeterminantFactorization.lin, MvPowerSeries.coeff_one]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ}

theorem character_inv_coe_eq_inv (hC : Chr p W ab ψ) (v : W) :
    (((ψ v)⁻¹ : (padicIntMvPowerSeries p h)ˣ) : padicIntMvPowerSeries p h) = inv p h (ψ v : padicIntMvPowerSeries p h) := by
  rw [hC.2.2, ChainComplexLemmas.ap_inv_th]
  exact Units.inv_eq_of_mul_eq_one_right (by rw [hC.2.2]; exact re_th_inv _)

theorem re_bd_inv (hC : Chr p W ab ψ) :
    ProPSurfaceGroupDuality.bd (ψ ∘ s)⁻¹ = fun j => inv p h (ProPSurfaceGroupDuality.bd (ψ ∘ s) j) := by
  funext j
  simp only [ProPSurfaceGroupDuality.bd, Pi.inv_apply, Function.comp_apply, character_inv_coe_eq_inv hC, ChainComplexLemmas.ap_inv_sub, ChainComplexLemmas.ap_inv_one]

theorem re_base (hS : Sys p W g s) (hC : Chr p W ab ψ) :
    ProPSurfaceGroupDuality.rho (ψ ∘ s)⁻¹ = (fun j => inv p h (ProPSurfaceGroupDuality.rho (ψ ∘ s) j)) ∧
      ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s)⁻¹ = (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s)).map (inv p h) := by
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [surfaceRelator_comp_monoidHom, (TorsionPointWeights.pres_of_sys hS).1, map_one]
  have hB := ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 _ _ (ChainComplexLemmas.inversionAlgHom p h).toRingHom g 0 (ψ ∘ s) (ψ ∘ s)⁻¹ hrel fun j => by
    simp [ChainComplexLemmas.inversionAlgHom_apply, character_inv_coe_eq_inv hC]
  refine ⟨?_, ?_⟩
  · rw [hB.1]; funext j; simp [ChainComplexLemmas.inversionAlgHom_apply]
  · rw [hB.2.2]; ext i j; simp [ChainComplexLemmas.inversionAlgHom_apply]

variable (N : Subgroup F)

theorem re_d (hC : Chr p W ab ψ) (z : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) :
    (al p s ab ψ N).d z = ProPSurfaceGroupDuality.bd (ψ ∘ s) ⬝ᵥ (fun j => z (eG g j)) := by
  show ∑ r, z r * (th p (ab (s ((eG g).symm r))) - 1) = _
  rw [← (eG g).sum_comp]
  simp only [Equiv.symm_apply_apply, dotProduct, ProPSurfaceGroupDuality.bd, Function.comp_apply, hC.2.2]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem re_b (z w : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) :
    (al p s ab ψ N).b z w = ProPSurfaceGroupDuality.bf (ψ ∘ s) (fun j => z (eG g j)) (fun j => inv p h (w (eG g j))) := by
  show (fun j => inv p h (w j)) ⬝ᵥ (Matrix.reindex (eG g) (eG g) (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s)) *ᵥ z) = _
  simp only [ProPSurfaceGroupDuality.bf, dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← (eG g).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← (eG g).sum_comp]
  simp

theorem re_rho_e : (fun j => (al p s ab ψ N).ρ (eG g j)) = ProPSurfaceGroupDuality.rho (ψ ∘ s) := by
  funext j; show ProPSurfaceGroupDuality.rho (ψ ∘ s) ((eG g).symm (eG g j)) = _; simp
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Real
