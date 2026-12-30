import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixCoercion

noncomputable section

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {act : OpenInertiaAction p h}

theorem lev_coord (f : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p h) (a : padicRationalSpace p h) (j : Fin h) :
    f a j = ∑ k, a k * f (Pi.single k 1) j := by
  have ha : a = ∑ k, a k • (Pi.single k 1 : padicRationalSpace p h) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

variable (act) in
def latticeActionMatrix (σ : padicInertiaSubgroup p) : Matrix (Fin h) (Fin h) ℤ_[p] := Matrix.of (openActionMatrixEntry p act σ)

theorem lev_mat_mul
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G) :
    latticeActionMatrix act (σ * τ) = latticeActionMatrix act τ * latticeActionMatrix act σ := by
  apply Matrix.map_injective congruenceLevelSet_inj
  dsimp only
  rw [Matrix.map_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, latticeActionMatrix, Matrix.of_apply, inertiaCongruenceLevelSet_mat_coe hA]
  rw [act.fn_mul hσ hτ]
  show act σ (act τ (Pi.single i 1)) j = _
  exact lev_coord (act σ).toLinearMap _ j

theorem lev_mat_one
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) :
    latticeActionMatrix act 1 = 1 := by
  apply Matrix.map_injective congruenceLevelSet_inj
  dsimp only
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  ext i j
  rw [Matrix.map_apply, latticeActionMatrix, Matrix.of_apply, inertiaCongruenceLevelSet_mat_coe hA, act.fn_one, Matrix.one_apply]
  show (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) j = _
  rw [Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (Ne.symm hij), if_neg hij]

variable (act) in
def levelSubgroupOfAction
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) (n : ℕ) :
    Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ act.G ∧ σ ∈ inertiaCongruenceLevelSet p act n}
  one_mem' := by
    refine ⟨act.G.one_mem, (AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).one_mem, (congruenceLevelSet_iff n (latticeActionMatrix act _)).2 ?_⟩
    rw [lev_mat_one hA, Matrix.map_one _ (map_zero _) (map_one _)]
  mul_mem' := by
    rintro a b ⟨haG, ha1, ha2⟩ ⟨hbG, hb1, hb2⟩
    refine ⟨act.G.mul_mem haG hbG, (AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).mul_mem ha1 hb1,
      (congruenceLevelSet_iff n (latticeActionMatrix act _)).2 ?_⟩
    have ha2 := (congruenceLevelSet_iff n (latticeActionMatrix act _)).1 ha2
    have hb2 := (congruenceLevelSet_iff n (latticeActionMatrix act _)).1 hb2
    rw [lev_mat_mul hA haG hbG, Matrix.map_mul (f := PadicInt.toZModPow (p := p) n), ha2, hb2, mul_one]
  inv_mem' := by
    rintro a ⟨haG, ha1, ha2⟩
    refine ⟨act.G.inv_mem haG, (AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n).inv_mem ha1,
      (congruenceLevelSet_iff n (latticeActionMatrix act _)).2 ?_⟩
    have ha2 := (congruenceLevelSet_iff n (latticeActionMatrix act _)).1 ha2
    have h1 := lev_mat_mul hA (act.G.inv_mem haG) haG
    rw [inv_mul_cancel, lev_mat_one hA] at h1
    have h2 := congrArg (fun M => M.map (PadicInt.toZModPow (p := p) n)) h1
    simp only [Matrix.map_mul (f := PadicInt.toZModPow (p := p) n), ha2, one_mul] at h2
    rw [← h2, Matrix.map_one _ (map_zero _) (map_one _)]

theorem isOpen_levelSubgroupOfAction
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hc : ∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) (n : ℕ) :
    IsOpen (levelSubgroupOfAction act hA n : Set (padicInertiaSubgroup p)) := by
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
  filter_upwards [act.G_open.mem_nhds act.G.one_mem, (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n).mem_nhds h1, hall]
    with σ hG hg hm
  refine ⟨hG, hg, fun i j => ?_⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have e1 : PadicInt.Coe.ringHom (openActionMatrixEntry p act σ i j - if i = j then 1 else 0 : ℤ_[p]) =
      act σ (Pi.single i 1) j - act 1 (Pi.single i 1) j := by
    have h1' := inertiaCongruenceLevelSet_mat_coe hA 1 i j
    have h1'' : openActionMatrixEntry p act 1 i j = (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j := by
      rw [← lev_mat_one hA]; rfl
    rw [h1''] at h1'
    rw [map_sub, inertiaCongruenceLevelSet_mat_coe hA, ← h1']
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have e2 : ‖(openActionMatrixEntry p act σ i j - if i = j then 1 else 0 : ℤ_[p])‖ =
      ‖PadicInt.Coe.ringHom (openActionMatrixEntry p act σ i j - if i = j then 1 else 0 : ℤ_[p])‖ := rfl
  rw [e2, e1, ← dist_eq_norm]
  exact (Metric.mem_ball.1 (hm i j)).le

theorem mem_congruenceLevelSet_of_mem_levelSubgroup
    {hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1} {n : ℕ}
    {σ : padicInertiaSubgroup p} (hσ : σ ∈ levelSubgroupOfAction act hA n) : σ ∈ inertiaCongruenceLevelSet p act n := hσ.2

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
