import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.ApproximateGeneration

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

open AbsoluteGrothendieck.SenFunctionGaussPoints.U

theorem fr_iter {M N : Type} [NormedAddCommGroup M] [NormedAddCommGroup N] [IsUltrametricDist M]
    [CompleteSpace M] (Φ : M →+ N) (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hap : ∀ y : N, ∃ x : M, ‖x‖ ≤ ‖y‖ ∧ ‖y - Φ x‖ ≤ θ * ‖y‖) (y : N) :
    ∃ x : M, ‖x‖ ≤ ‖y‖ ∧ Φ x = y := by
  choose s hs1 hs2 using hap
  set T : N → N := fun z => z - Φ (s z) with hT
  have hn : ∀ n : ℕ, ‖T^[n] y‖ ≤ ‖y‖ * θ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_left_comm]
      exact (hs2 _).trans (mul_le_mul_of_nonneg_left ih h0)
  have hsum : Summable fun n : ℕ => s (T^[n] y) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left ‖y‖)
      fun n => (hs1 _).trans (hn n)
  have hc : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ 1 (by simpa using hΦ)
  refine ⟨∑' n, s (T^[n] y), IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg y)
    fun n => (hs1 _).trans ((hn n).trans
      (mul_le_of_le_one_right (norm_nonneg y) (pow_le_one₀ h0 h1.le))), ?_⟩
  have hp : ∀ n : ℕ, Φ (∑ i ∈ Finset.range n, s (T^[i] y)) = y - T^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply']
      generalize T^[n] y = z
      simp only [hT]
      abel
  have l1 := (hc.tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have l2 : Filter.Tendsto (fun n : ℕ => T^[n] y) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm hn ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul ‖y‖
  have l3 := (tendsto_const_nhds (x := y)).sub l2
  rw [sub_zero] at l3
  exact tendsto_nhds_unique (l1.congr hp) l3

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {σ ι : Type} [Fintype σ] [Fintype ι] {A : σ → MvPowerSeries σ K} {u : ι → MvPowerSeries σ K}

theorem isInUnitTateAlgebra_and_gaussNorm_le_pi_norm (h : ι → TA K σ) (l : ι) : IsInUnitTateAlgebra (h l).val ∧ gn (h l).val ≤ ‖h‖ :=
  ⟨(h l).restricted, norm_le_pi_norm h l⟩

def fr_Phi (D : fr_D A u) : (ι → TA K σ) →+ TA K σ where
  toFun h := polyradiusTateAlgebra₂.mk (substLinearCombination A u fun l => (h l).val) (substLinearCombination_isInUnitTateAlgebra_and_le D (norm_nonneg h) (isInUnitTateAlgebra_and_gaussNorm_le_pi_norm h)).1
  map_zero' := polyradiusTateAlgebra₂.ext (substLinearCombination_zero D)
  map_add' h h' := polyradiusTateAlgebra₂.ext (substLinearCombination_add D (fun l => (h l).val) (fun l => (h' l).val))

theorem fr_Free : FreenessStatement p := by
  intro K _ _ _ r σ ι _ _ A Ab u ub h0 hA hu hgen f hf
  have D : fr_D A u := ⟨h0, fun i => (hA i).1, fun i => (hA i).2.1, fun l => (hu l).1,
    fun l => (hasIntegralCoeffs_iff_gaussNorm_le_one (hu l).1).1 (hu l).2.1⟩
  have lift : ∀ (φ : MvPowerSeries σ K) (P : MvPolynomial σ r.k), IsRed r φ P →
      ∃ θ : ℝ, θ < 1 ∧ ∀ θ' : ℝ, θ ≤ θ' → fr_Ap A u θ' 1 φ := by
    intro φ P hP
    obtain ⟨hb, e⟩ := hgen P
    choose h hh _ using fun l => exists_lift r (hb l)
    have h2 : IsRed r (substLinearCombination A u fun l => (h l : MvPowerSeries σ K)) P := by
      rw [e]
      exact isRed_sum _ fun l _ => (hu l).mul (IsRed.subst h0 hA (hh l))
    exact ⟨_, hP.gaussNorm_sub_lt_one_of_isRed h2, fun θ' hθ => ⟨hP.1, _,
      fun l => ⟨(hh l).1, (hasIntegralCoeffs_iff_gaussNorm_le_one (hh l).1).1 (hh l).2.1⟩, by rwa [mul_one]⟩⟩
  obtain ⟨θ1, hθ1, h1⟩ := lift 1 1 isRed_one
  choose θ2 hθ2 h2 using fun x : σ × ι => lift _ _ ((isRed_X x.1).mul (hu x.2))
  obtain ⟨θ, hθ0, hθ, hθa, hθb⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ θ1 ≤ θ ∧ ∀ x, θ2 x ≤ θ := by
    have hev : ∀ᶠ θ in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < θ ∧ θ < 1 ∧ θ1 ≤ θ ∧ ∀ x, θ2 x ≤ θ := by
      refine Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds one_pos))
        (Filter.Eventually.and self_mem_nhdsWithin ?_)
      refine Filter.Eventually.and (nhdsWithin_le_nhds (le_mem_nhds hθ1)) ?_
      exact Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (le_mem_nhds (hθ2 x))
    exact hev.exists
  obtain ⟨x, hx, e⟩ := fr_iter (fr_Phi D) (fun h => (substLinearCombination_isInUnitTateAlgebra_and_le D (norm_nonneg h) (isInUnitTateAlgebra_and_gaussNorm_le_pi_norm h)).2)
    hθ0.le hθ (fun y => by
      obtain ⟨-, h, hh, e⟩ := fr_ap_all D hθ0 (h1 θ hθa) (fun i l => h2 (i, l) θ (hθb _))
        y.restricted
      exact ⟨fun l => polyradiusTateAlgebra₂.mk (h l) (hh l).1,
        (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun l => (hh l).2, e⟩) (polyradiusTateAlgebra₂.mk f hf)
  exact ⟨fun l => (x l).val, fun l => ⟨(x l).restricted, (isInUnitTateAlgebra_and_gaussNorm_le_pi_norm x l).2.trans hx⟩,
    (congrArg polyradiusTateAlgebra₂.val e).symm⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs
