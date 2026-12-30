import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TrivialRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_mul₂ (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem inertia_smul_finset_sum {ι : Type*} (s : Finset ι) (σ : padicInertiaSubgroup p) (f : ι → ℂ_[p]) :
    σ • (∑ i ∈ s, f i) = ∑ i ∈ s, σ • f i :=
  map_sum (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) f s

theorem inertia_mul_smul₂ (σ τ : padicInertiaSubgroup p) (y : ℂ_[p]) : (σ * τ) • y = σ • (τ • y) :=
  mul_smul (σ : padicAbsGaloisGroup p) (τ : padicAbsGaloisGroup p) y

theorem inertia_one_smul (y : ℂ_[p]) : (1 : padicInertiaSubgroup p) • y = y :=
  one_smul (padicAbsGaloisGroup p) y

theorem norm_inertia_smul (σ : padicInertiaSubgroup p) (y : ℂ_[p]) : ‖σ • y‖ = ‖y‖ :=
  (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).isom σ y

def cyclotomicTwistedAction (σ : padicInertiaSubgroup p) (y : ℂ_[p]) : ℂ_[p] :=
  (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) * σ • y

theorem cyclotomicTwistedAction_mul₃ (σ τ : padicInertiaSubgroup p) (y : ℂ_[p]) :
    cyclotomicTwistedAction (σ * τ) y = cyclotomicTwistedAction σ (cyclotomicTwistedAction τ y) := by
  unfold cyclotomicTwistedAction
  rw [map_mul, Units.val_mul, map_mul, inertia_mul_smul₂, inertia_smul_mul₂, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe]
  ring

theorem cyclotomicTwistedAction_add₂ (σ : padicInertiaSubgroup p) (y z : ℂ_[p]) :
    cyclotomicTwistedAction σ (y + z) = cyclotomicTwistedAction σ y + cyclotomicTwistedAction σ z := by
  unfold cyclotomicTwistedAction
  rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_add, mul_add]

theorem cyclotomicTwistedAction_sub (σ : padicInertiaSubgroup p) (y z : ℂ_[p]) :
    cyclotomicTwistedAction σ (y - z) = cyclotomicTwistedAction σ y - cyclotomicTwistedAction σ z := by
  unfold cyclotomicTwistedAction
  rw [AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_sub, mul_sub]

theorem cyclotomicTwistedAction_sum₂ {ι : Type*} (s : Finset ι) (σ : padicInertiaSubgroup p) (f : ι → ℂ_[p]) :
    cyclotomicTwistedAction σ (∑ i ∈ s, f i) = ∑ i ∈ s, cyclotomicTwistedAction σ (f i) := by
  unfold cyclotomicTwistedAction
  rw [inertia_smul_finset_sum, Finset.mul_sum]

theorem norm_cyclotomicTwistedAction (σ : padicInertiaSubgroup p) (y : ℂ_[p]) : ‖cyclotomicTwistedAction σ y‖ = ‖y‖ := by
  unfold cyclotomicTwistedAction
  rw [norm_mul, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, PadicInt.norm_units, one_mul, norm_inertia_smul]

theorem cyclotomicTwistedAction_mul_of_smul_eq (σ : padicInertiaSubgroup p) (y x : ℂ_[p]) (hx : σ • x = x) :
    cyclotomicTwistedAction σ (y * x) = cyclotomicTwistedAction σ y * x := by
  unfold cyclotomicTwistedAction
  rw [inertia_smul_mul₂, hx, mul_assoc]

theorem cyclotomicTwistedAction_mul_smul (σ : padicInertiaSubgroup p) (y x : ℂ_[p]) :
    cyclotomicTwistedAction σ (y * x) = cyclotomicTwistedAction σ y * σ • x := by
  unfold cyclotomicTwistedAction
  rw [inertia_smul_mul₂, mul_assoc]

theorem padicComplex_norm_tsum_le_of_forall_le {f : ℕ → ℂ_[p]} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ k, ‖f k‖ ≤ M) :
    ‖∑' k, f k‖ ≤ M := by
  by_cases hs : Summable f
  · exact le_of_tendsto' ((continuous_norm.tendsto _).comp hs.hasSum) fun s =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun i _ => hf i
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]; exact hM

theorem summable_mul_of_tendsto_zero_of_norm_le {f : ℕ → ℂ_[p]} {lam : ℕ → ℂ_[p]} {M : ℝ}
    (hl : Tendsto lam atTop (𝓝 0)) (hf : ∀ k, ‖f k‖ ≤ M) : Summable fun k => lam k * f k := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have h1 : Tendsto (fun k => ‖lam k‖ * M) atTop (𝓝 0) := by
    simpa using (hl.norm).mul_const M
  refine squeeze_zero_norm (fun k => ?_) h1
  rw [norm_mul]
  have := hf k
  by_cases hM : 0 ≤ M
  · exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  · exact absurd ((norm_nonneg _).trans this) hM

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
