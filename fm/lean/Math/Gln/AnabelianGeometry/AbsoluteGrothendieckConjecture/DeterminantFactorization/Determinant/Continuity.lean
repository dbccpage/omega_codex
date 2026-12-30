import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MaximalIdealGaussNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.MaximalIdealPowers
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_eq_zero_of_forall_pow_dvd₄ {x : ℤ_[p]} (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  have hb : ∀ k : ℕ, ‖x‖ ≤ ((p : ℝ)⁻¹) ^ k := fun k => by
    obtain ⟨y, rfl⟩ := h k
    rw [norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
  have ht : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem exists_inv_prime_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ((p : ℝ)⁻¹) ^ N < ε :=
  exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem continuous_coeff_push_coeffs (hPC : SubstitutionJointContinuity p) {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (I : Fin h →₀ ℕ) :
    Continuous fun t : (Fin j →₀ ℕ) → ℤ_[p] => coeff I (push p y (t : padicIntMvPowerSeries p j)) := by
  have := (hPC ((Fin j →₀ ℕ) → ℤ_[p]) Set.univ j h).1 (fun _ => y) (fun t => (t : padicIntMvPowerSeries p j))
    (fun _ _ => continuousOn_const) (fun J => (continuous_apply J).continuousOn) I
  exact continuousOn_univ.mp this

theorem continuousOn_coeff_mul_inertia (hPC : SubstitutionJointContinuity p) {h : ℕ} (S : Set (padicInertiaSubgroup p)) {f g : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
    (hf : ∀ I, ContinuousOn (fun σ => coeff I (f σ)) S) (hg : ∀ I, ContinuousOn (fun σ => coeff I (g σ)) S) :
    ∀ I, ContinuousOn (fun σ => coeff I (f σ * g σ)) S :=
  (hPC (padicInertiaSubgroup p) S h h).2 f g hf hg

section
variable {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)}

theorem semilinearModuleData_seriesMatrix_one (hM : isSemilinearModuleData p H a U) : U 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  exact AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.eq_of_forall_sub_mem_maximalIdeal_pow p fun k => (hM.2.2.2.2 k).self_of_nhds H.one_mem i j

theorem semilinearModuleData_actionMatrix_one (hM : isSemilinearModuleData p H a U) : a 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  exact sub_eq_zero.mp (padicInt_eq_zero_of_forall_pow_dvd₄ fun k => (hM.2.2.1 k).self_of_nhds H.one_mem i j)

theorem U_tend (hM : isSemilinearModuleData p H a U) (i j : Fin h) (I : Fin h →₀ ℕ) :
    Tendsto (fun σ => coeff I (U σ i j)) (𝓝 1) (𝓝 (coeff I (U 1 i j))) := by
  rw [semilinearModuleData_seriesMatrix_one hM, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_inv_prime_pow_lt (p := p) hε
  filter_upwards [hM.2.2.2.2 (N + I.degree), hM.1.mem_nhds H.one_mem] with σ hσ hσH
  have hm : ‖coeff I (U σ i j - (1 : Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)) i j)‖ ≤
      (p : ℝ) ^ (-((N + I.degree - I.degree : ℕ) : ℤ)) :=
    AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.maxIdeal_pow_le_maxIdealPowBoundIdeal p h _ (hσ hσH i j) I
  rw [Nat.add_sub_cancel, zpow_neg, zpow_natCast, ← inv_pow, map_sub] at hm
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hm hN

theorem a_tend (hM : isSemilinearModuleData p H a U) (i j : Fin h) :
    Tendsto (fun σ => a σ i j) (𝓝 1) (𝓝 (a 1 i j)) := by
  rw [semilinearModuleData_actionMatrix_one hM, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_inv_prime_pow_lt (p := p) hε
  filter_upwards [hM.2.2.1 N, hM.1.mem_nhds H.one_mem] with σ hσ hσH
  obtain ⟨y, hy⟩ := hσ hσH i j
  rw [dist_eq_norm, hy, norm_mul, norm_pow, PadicInt.norm_p]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)) hN

theorem tend_shift (σ0 : padicInertiaSubgroup p) : Tendsto (fun σ => σ0⁻¹ * σ) (𝓝 σ0) (𝓝 1) := by
  have := (continuous_const_mul σ0⁻¹).tendsto σ0
  simpa only [inv_mul_cancel] using this

theorem semilinearModuleData_continuousOn_actionMatrix (hM : isSemilinearModuleData p H a U) (i j : Fin h) : ContinuousOn (fun σ => a σ i j) H := by
  intro σ0 hσ0
  apply ContinuousAt.continuousWithinAt
  have hev : (fun σ => a σ i j) =ᶠ[𝓝 σ0] fun σ => ∑ l, a (σ0⁻¹ * σ) i l * a σ0 l j := by
    filter_upwards [hM.1.mem_nhds hσ0] with σ hσ
    have := hM.2.1 σ0 hσ0 (σ0⁻¹ * σ) (H.mul_mem (H.inv_mem hσ0) hσ)
    rw [mul_inv_cancel_left] at this
    rw [this, Matrix.mul_apply]
  refine ContinuousAt.congr ?_ hev.symm
  unfold ContinuousAt
  simp only [inv_mul_cancel]
  exact tendsto_finsetSum _ fun l _ => ((a_tend hM i l).comp (tend_shift σ0)).mul_const _

theorem semilinearModuleData_continuousOn_coeff (hPC : SubstitutionJointContinuity p) (hM : isSemilinearModuleData p H a U) (i j : Fin h) (I : Fin h →₀ ℕ) :
    ContinuousOn (fun σ => coeff I (U σ i j)) H := by
  intro σ0 hσ0
  apply ContinuousAt.continuousWithinAt
  have hev : (fun σ => coeff I (U σ i j)) =ᶠ[𝓝 σ0]
      fun σ => ∑ l, coeff I (U σ0 i l * push p (a σ0) (U (σ0⁻¹ * σ) l j)) := by
    filter_upwards [hM.1.mem_nhds hσ0] with σ hσ
    have := hM.2.2.2.1 σ0 hσ0 (σ0⁻¹ * σ) (H.mul_mem (H.inv_mem hσ0) hσ)
    rw [mul_inv_cancel_left] at this
    rw [this, Matrix.mul_apply, map_sum]
    rfl
  refine ContinuousAt.congr ?_ hev.symm
  unfold ContinuousAt
  simp only [inv_mul_cancel]
  refine tendsto_finsetSum _ fun l _ => ?_
  have hΦ : Continuous fun t : (Fin h →₀ ℕ) → ℤ_[p] =>
      coeff I (U σ0 i l * push p (a σ0) (t : padicIntMvPowerSeries p h)) :=
    continuousOn_univ.mp ((hPC ((Fin h →₀ ℕ) → ℤ_[p]) Set.univ h h).2 (fun _ => U σ0 i l)
      (fun t => push p (a σ0) (t : padicIntMvPowerSeries p h)) (fun _ => continuousOn_const)
      (fun J => (continuous_coeff_push_coeffs hPC (a σ0) J).continuousOn) I)
  have hg : Tendsto (fun σ => fun J => coeff J (U (σ0⁻¹ * σ) l j)) (𝓝 σ0)
      (𝓝 fun J => coeff J (U 1 l j)) :=
    tendsto_pi_nhds.2 fun J => (U_tend hM l j J).comp (tend_shift σ0)
  exact (hΦ.tendsto _).comp hg

theorem CC_det (hPC : SubstitutionJointContinuity p) (S : Set (padicInertiaSubgroup p)) (M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h))
    (hM : ∀ i j I, ContinuousOn (fun σ => coeff I (M σ i j)) S) :
    ∀ I, ContinuousOn (fun σ => coeff I (M σ).det) S := by
  intro I
  simp only [Matrix.det_apply', map_sum]
  refine continuousOn_finsetSum _ fun π _ => ?_
  have hp : ∀ I, ContinuousOn (fun σ => coeff I (∏ i, M σ (π i) i)) S := by
    have := Finset.prod_induction (s := Finset.univ) (fun i => fun σ => M σ (π i) i)
      (fun G : padicInertiaSubgroup p → padicIntMvPowerSeries p h => ∀ I, ContinuousOn (fun σ => coeff I (G σ)) S)
      (fun f g hf hg => continuousOn_coeff_mul_inertia hPC S hf hg) (fun _ => continuousOn_const) (fun i _ => hM (π i) i)
    intro I
    simpa only [Finset.prod_apply] using this I
  exact continuousOn_coeff_mul_inertia hPC S (fun J => continuousOn_const) hp I
end

end
end AbsoluteGrothendieck.DeterminantFactorization.De
