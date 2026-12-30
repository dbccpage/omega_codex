import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.Instances.CoboundaryData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Example.HodgeTateTwist

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbIn

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cyclotomicChar_inertia_mul (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := by
  unfold inertiaCyclotomicCharVal
  rw [map_mul, Units.val_mul]

theorem cyclotomicChar_inertia_one : inertiaCyclotomicCharVal p (1 : padicInertiaSubgroup p) = 1 := by
  unfold inertiaCyclotomicCharVal
  rw [map_one, Units.val_one]

theorem tateTwist_matrix_entry_eq_ite (σ : padicInertiaSubgroup p) (i j : Fin (1 + 1 + 0)) :
    latticeActionMatrixEntry p (cyclotomicTwistAction₂ p) σ i j = if i = j then inertiaCyclotomicCharVal p σ else 0 := by
  have e : cyclotomicTwistAction₂ p σ (Pi.single i 1) j = ((if i = j then inertiaCyclotomicCharVal p σ else 0 : ℤ_[p]) : ℚ_[p]) := by
    rw [AbsoluteGrothendieck.GaussPointSenTheory.Inst.cyclotomicTwistAction_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Pi.single_eq_of_ne (Ne.symm hij)]
      simp [hij]
  have hx : ‖cyclotomicTwistAction₂ p σ (Pi.single i 1) j‖ ≤ 1 := by
    rw [e]; exact PadicInt.norm_le_one _
  unfold latticeActionMatrixEntry
  exact (dif_pos hx).trans (Subtype.ext e)

abbrev tateTwistMatrix : padicInertiaSubgroup p → Matrix (Fin (1 + 1 + 0)) (Fin (1 + 1 + 0)) ℤ_[p] :=
  fun τ => Matrix.of (latticeActionMatrixEntry p (cyclotomicTwistAction₂ p) τ)

theorem tateTwistSubst_eq_galoisSubst (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p (1 + 1 + 0)) :
    latticeActionSubst p (cyclotomicTwistAction₂ p) σ f = AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p tateTwistMatrix σ f := rfl

theorem tateTwistMatrix_mul (σ τ : padicInertiaSubgroup p) :
    (tateTwistMatrix (σ * τ) : Matrix (Fin (1 + 1 + 0)) (Fin (1 + 1 + 0)) ℤ_[p]) =
      tateTwistMatrix τ * tateTwistMatrix σ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [tateTwistMatrix, Matrix.of_apply, tateTwist_matrix_entry_eq_ite, cyclotomicChar_inertia_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem tateTwistSubst_mul_apply (σ τ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p (1 + 1 + 0)) :
    latticeActionSubst p (cyclotomicTwistAction₂ p) (σ * τ) f = latticeActionSubst p (cyclotomicTwistAction₂ p) σ (latticeActionSubst p (cyclotomicTwistAction₂ p) τ f) :=
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_mul tateTwistMatrix (tateTwistMatrix_mul σ τ) f

theorem tateTwistSubst_map_mul (σ : padicInertiaSubgroup p) (f g : padicIntMvPowerSeries p (1 + 1 + 0)) :
    latticeActionSubst p (cyclotomicTwistAction₂ p) σ (f * g) = latticeActionSubst p (cyclotomicTwistAction₂ p) σ f * latticeActionSubst p (cyclotomicTwistAction₂ p) σ g := by
  rw [tateTwistSubst_eq_galoisSubst, tateTwistSubst_eq_galoisSubst, tateTwistSubst_eq_galoisSubst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_ringHom, map_mul]

theorem tateTwistSubst_map_one (σ : padicInertiaSubgroup p) : latticeActionSubst p (cyclotomicTwistAction₂ p) σ (1 : padicIntMvPowerSeries p (1 + 1 + 0)) = 1 := by
  rw [tateTwistSubst_eq_galoisSubst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_ringHom, map_one]

theorem pwK_zero (φ : ℤ_[p] →+* ℚ_[p]) {h : ℕ} (i : Fin h) :
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver φ i 0 = 1 := by
  have := AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver_sum φ i (∅ : Finset (Fin 1)) (fun _ => 0)
  simpa using this

theorem galois_subst_binomialPower_eq_mul_chi (σ : padicInertiaSubgroup p) (i : Fin (1 + 1 + 0)) (a : ℤ_[p]) :
    latticeActionSubst p (cyclotomicTwistAction₂ p) σ (onePlusXPadicPow p i a) = onePlusXPadicPow p i (a * inertiaCyclotomicCharVal p σ) := by
  apply AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.mvPowerSeries_map_injective (φ := (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]))
    (fun _ _ h => Subtype.ext h)
  rw [tateTwistSubst_eq_galoisSubst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_galoisSubst_eq_subst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_padicBinomialPow_eq_subst,
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_padicBinomialPow_eq_subst]
  change subst _ (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver _ i a) = AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.binomialPowerOver _ i (a * inertiaCyclotomicCharVal p σ)
  rw [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.subst_binomialPowerOver_eq_prod, Finset.prod_eq_single i]
  · simp only [tateTwistMatrix, Matrix.of_apply, tateTwist_matrix_entry_eq_ite, ↓reduceIte]
  · intro k _ hk
    simp only [tateTwistMatrix, Matrix.of_apply, tateTwist_matrix_entry_eq_ite, if_neg (Ne.symm hk), mul_zero]
    exact pwK_zero _ k
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem prod_sub_one_mem_ideal_of_forall {R : Type*} [CommRing R] (J : Ideal R) {ι : Type*} (s : Finset ι)
    (f : ι → R) (hf : ∀ i ∈ s, f i - 1 ∈ J) : (∏ i ∈ s, f i) - 1 ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk]
    have e : f k * ∏ i ∈ s, f i - 1 = (f k - 1) * ∏ i ∈ s, f i + ((∏ i ∈ s, f i) - 1) := by ring
    rw [e]
    exact J.add_mem (J.mul_mem_right _ (hf k (Finset.mem_insert_self k s))) 
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem binomialPower_sub_one_mem_pow_of_dvd {h : ℕ} (i : Fin h) (k : ℕ) {a : ℤ_[p]} (ha : (p : ℤ_[p]) ^ k ∣ a) :
    onePlusXPadicPow p i a - 1 ∈ padicSeriesMaximalIdeal p h ^ k := by
  obtain ⟨b, rfl⟩ := ha
  exact Ideal.pow_le_pow_right (Nat.le_succ k) (AbsoluteGrothendieck.AbelRelationTateTwists.U.binomialPower_sub_one_mem_pow_succ (p := p) i k b)

theorem C_mem_maximalIdeal_pow_of_dvd {h : ℕ} (k : ℕ) {a : ℤ_[p]} (ha : (p : ℤ_[p]) ^ k ∣ a) :
    (C a : padicIntMvPowerSeries p h) ∈ padicSeriesMaximalIdeal p h ^ k := by
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (AbsoluteGrothendieck.AbelRelationTateTwists.U.C_prime_mem_padicMaximalIdeal (p := p)) k)

theorem eventually_pow_dvd_nhds_one {f : padicInertiaSubgroup p → ℤ_[p]} (hf : Continuous f) (h1 : f 1 = 0) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ f σ := by
  have hT : Tendsto f (𝓝 1) (𝓝 0) := by
    have := hf.tendsto 1
    rwa [h1] at this
  have hp : (0 : ℝ) < (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  filter_upwards [(Metric.tendsto_nhds.1 hT) _ hp] with σ hσ
  rw [dist_zero_right] at hσ
  have hle : ‖f σ‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    refine hσ.le.trans (zpow_le_zpow_right₀ ?_ (by omega))
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (f σ) k).1 hle)

theorem zpow_dvd (a : ℤ_[p]ˣ) (w : ℤ) (k : ℕ) (ha : (p : ℤ_[p]) ^ k ∣ (a : ℤ_[p]) - 1) :
    (p : ℤ_[p]) ^ k ∣ ((a ^ w : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  set J : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ k} with hJ
  set π := Ideal.Quotient.mk J
  have h1 : Units.map π.toMonoidHom a = 1 := by
    ext
    show π (a : ℤ_[p]) = 1
    rw [← map_one π, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.2 ha
  have h2 : π ((a ^ w : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have := congrArg (fun x : (ℤ_[p] ⧸ J)ˣ => (x : ℤ_[p] ⧸ J)) (congrArg (· ^ w) h1)
    simp only [← map_zpow, one_zpow, Units.val_one] at this
    exact this
  rw [← map_one π, Ideal.Quotient.eq] at h2
  exact Ideal.mem_span_singleton.1 h2

theorem isRankOneCocycle_cyclotomicPowCocycle (w0 : ℤ) :
    isRankOneCocycle p (cyclotomicTwistAction₂ p) ⊤ (cyclotomicPowCocycle p (1 + 1 + 0) w0) := by
  refine ⟨isOpen_univ, ?_, fun σ _ τ _ => ?_, fun k => ?_⟩
  · simp [cyclotomicPowCocycle]
  · unfold cyclotomicPowCocycle
    rw [actionSubst_C, ← map_mul, map_mul, mul_zpow, Units.val_mul]
  · have hc : Continuous fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 :=
      (inertiaCyclotomicChar_cont (p := p)).sub continuous_const
    filter_upwards [eventually_pow_dvd_nhds_one hc (by simp) k] with σ hσ _
    unfold cyclotomicPowCocycle
    rw [← map_one C, ← map_sub]
    exact C_mem_maximalIdeal_pow_of_dvd k (zpow_dvd _ w0 k hσ)

theorem isRankOneCocycle_binomialCocycle (y : padicInertiaSubgroup p → Fin (1 + 1 + 0) → ℤ_[p]) (hy : Continuous y)
    (hyc : ∀ σ τ i, ((y (σ * τ) i : ℤ_[p]) : ℚ_[p]) =
      (y σ i : ℚ_[p]) + cyclotomicTwistAction₂ p σ (fun j => (y τ j : ℚ_[p])) i) :
    isRankOneCocycle p (cyclotomicTwistAction₂ p) ⊤ (binomialCocycle p y) := by
  have hyz : ∀ σ τ i, y (σ * τ) i = y σ i + inertiaCyclotomicCharVal p σ * y τ i := fun σ τ i => by
    apply Subtype.ext
    rw [hyc, AbsoluteGrothendieck.GaussPointSenTheory.Inst.cyclotomicTwistAction_apply]
    push_cast
    rfl
  have hy1 : ∀ i, y 1 i = 0 := fun i => by
    have := hyz 1 1 i
    rw [mul_one, cyclotomicChar_inertia_one, one_mul] at this
    linear_combination (-1 : ℤ_[p]) * this
  refine ⟨isOpen_univ, ?_, fun σ _ τ _ => ?_, fun k => ?_⟩
  · unfold binomialCocycle
    simp only [hy1, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_zero, Finset.prod_const_one]
  · unfold binomialCocycle
    rw [tateTwistSubst_eq_galoisSubst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_ringHom, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst_ringHom, ← tateTwistSubst_eq_galoisSubst, galois_subst_binomialPower_eq_mul_chi,
      ← AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_add, hyz, mul_comm (y τ i)]
  · have hev : ∀ i, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ y σ i := fun i =>
      eventually_pow_dvd_nhds_one ((continuous_apply i).comp hy) (hy1 i) k
    filter_upwards [eventually_all.2 hev] with σ hσ _
    exact prod_sub_one_mem_ideal_of_forall _ _ _ fun i _ => binomialPower_sub_one_mem_pow_of_dvd i k (hσ i)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbIn
