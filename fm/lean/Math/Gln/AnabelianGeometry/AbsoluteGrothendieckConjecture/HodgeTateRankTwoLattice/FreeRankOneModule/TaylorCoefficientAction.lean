import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.TwistedRankOneModule.CocycleGaloisData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main

noncomputable section

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

section Mat

variable {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))

theorem congruenceLevelSet_coord (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h) (j : Fin h) :
    act σ a j = ∑ k, a k * act σ (Pi.single k 1) j := by
  have ha : a = ∑ k, a k • (Pi.single k 1 : padicRationalSpace p h) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

theorem congruenceLevelSet_single_le (i : Fin h) (k : Fin h) : ‖(Pi.single i 1 : padicRationalSpace p h) k‖ ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> simp

variable {act}

theorem congruenceLevelSet_mat_coe
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (σ : padicInertiaSubgroup p) (i j : Fin h) :
    PadicInt.Coe.ringHom (latticeActionMatrixEntry p act σ i j) = act σ (Pi.single i 1) j :=
  (congrArg PadicInt.Coe.ringHom
    (dif_pos (hA σ _ (congruenceLevelSet_single_le i) j) :
      latticeActionMatrixEntry p act σ i j = ⟨act σ (Pi.single i 1) j, hA σ _ (congruenceLevelSet_single_le i) j⟩)).trans rfl

variable (act) in
def galoisActionMatrix (σ : padicInertiaSubgroup p) : Matrix (Fin h) (Fin h) ℤ_[p] := Matrix.of (latticeActionMatrixEntry p act σ)

theorem congruenceLevelSet_inj : Function.Injective (PadicInt.Coe.ringHom (p := p)) :=
  fun _ _ hxy => PadicInt.ext hxy

theorem congruenceLevelSet_mat_mul
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (σ τ : padicInertiaSubgroup p) : galoisActionMatrix act (σ * τ) = galoisActionMatrix act τ * galoisActionMatrix act σ := by
  apply Matrix.map_injective congruenceLevelSet_inj
  dsimp only
  rw [Matrix.map_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, galoisActionMatrix, Matrix.of_apply, congruenceLevelSet_mat_coe hA]
  rw [map_mul]
  show act σ (act τ (Pi.single i 1)) j = _
  rw [congruenceLevelSet_coord act σ]

theorem congruenceLevelSet_mat_one (σ : padicInertiaSubgroup p) (hσ : σ = 1)
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) :
    galoisActionMatrix act σ = 1 := by
  subst hσ
  apply Matrix.map_injective congruenceLevelSet_inj
  dsimp only
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  ext i j
  rw [Matrix.map_apply, galoisActionMatrix, Matrix.of_apply, congruenceLevelSet_mat_coe hA, map_one, Matrix.one_apply]
  show (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) j = _
  rw [Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (Ne.symm hij), if_neg hij]

theorem congruenceLevelSet_dvd_iff (n : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem congruenceLevelSet_iff (n : ℕ) (M : Matrix (Fin h) (Fin h) ℤ_[p]) :
    (∀ i j, (p : ℤ_[p]) ^ n ∣ M i j - if i = j then 1 else 0) ↔
      M.map (PadicInt.toZModPow n) = 1 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [congruenceLevelSet_dvd_iff, Matrix.map_apply, Matrix.one_apply, map_sub, sub_eq_zero]
  split_ifs <;> simp

variable (act) in
def congruenceLevelSubgroup
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) (n : ℕ) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := congruenceLevelSet p act n
  one_mem' := by
    refine ⟨(AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).one_mem, (congruenceLevelSet_iff n (galoisActionMatrix act _)).2 ?_⟩
    rw [congruenceLevelSet_mat_one 1 rfl hA, Matrix.map_one _ (map_zero _) (map_one _)]
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨(AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).mul_mem ha1 hb1, (congruenceLevelSet_iff n (galoisActionMatrix act _)).2 ?_⟩
    have ha2 := (congruenceLevelSet_iff n (galoisActionMatrix act _)).1 ha2
    have hb2 := (congruenceLevelSet_iff n (galoisActionMatrix act _)).1 hb2
    rw [congruenceLevelSet_mat_mul hA, Matrix.map_mul (f := PadicInt.toZModPow (p := p) n), ha2, hb2, mul_one]
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨(AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).inv_mem ha1, (congruenceLevelSet_iff n (galoisActionMatrix act _)).2 ?_⟩
    have ha2 := (congruenceLevelSet_iff n (galoisActionMatrix act _)).1 ha2
    have h1 := congruenceLevelSet_mat_mul hA a⁻¹ a
    rw [inv_mul_cancel, congruenceLevelSet_mat_one 1 rfl hA] at h1
    have h2 := congrArg (fun M => M.map (PadicInt.toZModPow (p := p) n)) h1
    simp only [Matrix.map_mul (f := PadicInt.toZModPow (p := p) n), ha2, one_mul] at h2
    rw [← h2, Matrix.map_one _ (map_zero _) (map_one _)]

theorem congruenceLevelSet_open
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hc : ∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) (n : ℕ) :
    IsOpen (congruenceLevelSubgroup act hA n : Set (padicInertiaSubgroup p)) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have h1 : (1 : padicInertiaSubgroup p) ∈ {σ : padicInertiaSubgroup p | isOneModPow p n (cyclotomicCharPadicInt p σ)} := by
    simp [isOneModPow, cyclotomicCharPadicInt]
  have hε : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  have hij : ∀ i j : Fin h, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p),
      act σ (Pi.single i 1) j ∈ Metric.ball (act 1 (Pi.single i 1) j) ((p : ℝ) ^ (-(n : ℤ))) :=
    fun i j => ((continuous_apply j).comp (hc (Pi.single i 1))).continuousAt.eventually
      (Metric.ball_mem_nhds _ hε)
  have hall : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ i j : Fin h,
      act σ (Pi.single i 1) j ∈ Metric.ball (act 1 (Pi.single i 1) j) ((p : ℝ) ^ (-(n : ℤ))) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hij i j
  filter_upwards [(AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n).mem_nhds h1, hall] with σ hg hm
  refine ⟨hg, fun i j => ?_⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have e1 : PadicInt.Coe.ringHom (latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0 : ℤ_[p]) =
      act σ (Pi.single i 1) j - act 1 (Pi.single i 1) j := by
    have h1' := congruenceLevelSet_mat_coe hA 1 i j
    have h1'' : latticeActionMatrixEntry p act 1 i j = (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j := by
      rw [← congruenceLevelSet_mat_one 1 rfl hA]; rfl
    rw [h1''] at h1'
    rw [map_sub, congruenceLevelSet_mat_coe hA, ← h1']
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have e2 : ‖(latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0 : ℤ_[p])‖ =
      ‖PadicInt.Coe.ringHom (latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0 : ℤ_[p])‖ := rfl
  rw [e2, e1, ← dist_eq_norm]
  exact (Metric.mem_ball.1 (hm i j)).le
end Mat

theorem freeRankOneTaylorStatementA_proof : freeRankOneTaylorStatementA p := by
  intro e act c0 up hHT n
  exact ⟨congruenceLevelSubgroup act hHT.1 n, congruenceLevelSet_open hHT.1 hHT.2.1 n, rfl⟩

theorem congruenceLevelSet_smul_tsum {β : Type*} (σ : padicInertiaSubgroup p) (f : β → ℂ_[p]) :
    σ • ∑' b, f b = ∑' b, σ • f b := by
  show galoisExtendCompletion (σ : padicAbsGaloisGroup p) (∑' b, f b) = ∑' b, galoisExtendCompletion (σ : padicAbsGaloisGroup p) (f b)
  by_cases hf : Summable f
  · exact hf.map_tsum (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) (galoisExtendCompletion_continuous _)
  · have hg : ¬ Summable (fun b => galoisExtendCompletion (σ : padicAbsGaloisGroup p) (f b)) := by
      intro hs
      apply hf
      have := hs.map (galoisExtendCompletion ((σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (galoisExtendCompletion_continuous _)
      convert this using 1
      funext b
      show f b = (σ⁻¹ : padicInertiaSubgroup p) • (σ • f b)
      exact (inv_smul_smul σ (f b)).symm
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hg, map_zero]

theorem galoisActionOnTaylorCoeffs_proof : galoisActionOnTaylorCoeffs p := by
  intro h n z hz σ hσ f I
  have hzf : ∀ i, galoisExtendCompletion (σ : padicAbsGaloisGroup p) (z i) = z i := by
    intro i
    have h1 := AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx.smul_rootOfUnity_eq_of_isOneModPow n (1 + z i) (hz i) σ hσ
    have h2 : galoisExtendCompletion (σ : padicAbsGaloisGroup p) (1 + z i) = 1 + z i := h1
    rw [map_add, map_one] at h2
    exact add_left_cancel h2
  unfold padicSeriesTaylorCoeff
  rw [congruenceLevelSet_smul_tsum]
  congr 1
  funext J
  show galoisExtendCompletion (σ : padicAbsGaloisGroup p) _ = _
  rw [map_mul, map_prod]
  congr 1
  · exact AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe σ _
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_natCast, map_pow, hzf]

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
