import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.LevelsAndCells

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuous_lattice_form {ι : Type} [Fintype ι] (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) : Continuous s := by
  classical
  have h : (s : Lat p ι → ℤ_[p]) = fun x => ∑ i, x i • s (fun j => if i = j then 1 else 0) := by
    funext x; exact LinearMap.pi_apply_eq_sum_univ s x
  rw [h]
  fun_prop

theorem isClopen_form_closedBall {ι : Type} [Fintype ι] (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (c : ℤ_[p]) (r : ℝ)
    (hr : 0 < r) : IsClopen {y : Lat p ι | ‖s y - c‖ ≤ r} := by
  have e : {y : Lat p ι | ‖s y - c‖ ≤ r} = s ⁻¹' Metric.closedBall c r := by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [e]
  exact (IsUltrametricDist.isClopen_closedBall c hr.ne').preimage (continuous_lattice_form s)

theorem prime_zpow_pos (n : ℤ) : (0 : ℝ) < (p : ℝ) ^ n :=
  zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n

theorem SL_clopen {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ m : ℕ)
    (y₀ : ℤ_[p]) : IsClopen (SL p s s'' k C₀ m y₀) := by
  have e : SL p s s'' k C₀ m y₀ = {y | ‖s y - 1‖ ≤ (p : ℝ) ^ (-((k + m : ℕ) : ℤ))} ∩
      {y | ‖s'' y - y₀‖ ≤ (p : ℝ) ^ (-((C₀ + m : ℕ) : ℤ))} := rfl
  rw [e]
  exact (isClopen_form_closedBall s 1 _ (prime_zpow_pos _)).inter (isClopen_form_closedBall s'' y₀ _ (prime_zpow_pos _))

theorem exists_indicator_of_isClopen {ι : Type} [Fintype ι] (S : Set (Lat p ι)) (hS : IsClopen S) :
    ∃ g : LocallyConstant (Lat p ι) ℂ_[p], IsInd p g S :=
  AbsoluteGrothendieck.SecondMomentDistributions.D.existsClopenIndicator_holds (p := p) _ S hS

theorem SLc_ind {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ m : ℕ)
    (y₀ : ℤ_[p]) (x : Lat p ι) :
    ∃ g : LocallyConstant (Lat p ι) ℂ_[p], IsInd p g (SL p s s'' k C₀ m y₀ ∩ cell p 1 x) :=
  exists_indicator_of_isClopen _ ((SL_clopen s s'' k C₀ m y₀).inter (AbsoluteGrothendieck.SecondMomentDistributions.D.d_cell_clopen (p := p) 1 x))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
