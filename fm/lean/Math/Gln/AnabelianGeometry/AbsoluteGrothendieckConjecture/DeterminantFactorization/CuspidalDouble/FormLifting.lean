import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {D : Type} [Group D] [TopologicalSpace D]

theorem om_antisymm {g : ℕ} {W : Subgroup D} (a b : Fin g → W) (l l' : D → ℤ_[p]) :
    om p a b l l' = - om p a b l' l := by
  unfold om
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem om_linear_combination_right {g : ℕ} {W : Subgroup D} (a b : Fin g → W) (L l m : D → ℤ_[p]) (u v : ℤ_[p]) :
    om p a b L (fun w => u * l w - v * m w) = u * om p a b L l - v * om p a b L m := by
  unfold om
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem exists_padicInt_lift_of_isLocallyConstant {g : ℕ} {W : Subgroup D} {a b : Fin g → W} (hS : SurfSys p W g a b) {k : ℕ}
    (t : W →* Multiplicative (ZMod (p ^ k))) (ht : IsLocallyConstant t) :
    ∃ L : D → ℤ_[p], IsHom p W L ∧ ∀ w : W, PadicInt.toZModPow k (L w) = Multiplicative.toAdd (t w) := by
  have hG := gen_of_surf p hS
  obtain ⟨L, hL, hLe⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (fun j => (((Multiplicative.toAdd (t (Sum.elim a b j))).val : ℕ) : ℤ_[p]))
  have heq : t = homReductionModPow p hL k := zmodHom_ext_of_isAbelianPPowerBasis p hG ht (red_lc p hL k) (fun j => by
    rw [homReductionModPow_apply, hLe, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd])
  refine ⟨L, hL, fun w => ?_⟩
  have := DFunLike.congr_fun heq w
  rw [homReductionModPow_apply] at this
  rw [this, toAdd_ofAdd]

theorem surfSys_heisenberg_relation {g : ℕ} {W : Subgroup D} {a b : Fin g → W} (hS : SurfSys p W g a b) {k : ℕ}
    (η : W →* heisenbergZModPow₂ p k) : ∑ j, ((η (a j)).a * (η (b j)).b - (η (b j)).a * (η (a j)).b) = 0 := by
  have hrel := congrArg η hS.2.1
  rw [map_one, map_list_prod, List.map_ofFn] at hrel
  simp only [Function.comp_def, map_mul, map_inv, heisenbergZModPow_commutator] at hrel
  rw [heisenbergZModPow_prod_central] at hrel
  have := congrArg heisenbergZModPow₂.c hrel
  simpa using this

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
