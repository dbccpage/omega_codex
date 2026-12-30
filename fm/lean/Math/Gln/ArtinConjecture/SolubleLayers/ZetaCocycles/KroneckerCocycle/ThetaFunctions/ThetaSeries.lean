import Mathlib
noncomputable section
open Filter Topology Set
open scoped NNReal Nat
namespace ArtinSoluble.Z.K.Th
variable {V I : Type} [NormedAddCommGroup V]

theorem analyticAt_tsum_exp [NormedSpace ℂ V] (c : I → ℂ) (l : I → V →L[ℂ] ℂ)
    (hs : ∀ R : ℝ, 0 ≤ R → Summable fun i => ‖c i‖ * Real.exp (‖l i‖ * R)) (z : V) :
    AnalyticAt ℂ (fun z => ∑' i, c i * Complex.exp (l i z)) z := by
  obtain ⟨p, hp, hn⟩ : ∃ p : I → FormalMultilinearSeries ℂ V ℂ, (∀ i n z, (p i n fun _ => z) = c i * (l i z ^ n / n !)) ∧
      ∀ i n, ‖p i n‖ ≤ ‖c i‖ / n ! * ‖l i‖ ^ n := by
    refine ⟨fun i n => (c i / n !) • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap fun _ => l i,
      fun i n z => by simp; ring, fun i n => ?_⟩
    rw [norm_smul, norm_div, Complex.norm_natCast]; gcongr
    simpa using (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).norm_compContinuousLinearMap_le fun _ => l i
  have S (R : ℝ) (hR : 0 ≤ R) : Summable fun x : I × ℕ => ‖p x.1 x.2‖ * R ^ x.2 := by
    have e (i) : HasSum (fun n => ‖c i‖ * ((‖l i‖ * R) ^ n / n !)) (‖c i‖ * Real.exp (‖l i‖ * R)) := by
      rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (‖l i‖ * R)).mul_left ‖c i‖
    have : Summable fun x : I × ℕ => ‖c x.1‖ * ((‖l x.1‖ * R) ^ x.2 / x.2 !) := by
      rw [summable_prod_of_nonneg fun _ => by dsimp; positivity]; dsimp only
      exact ⟨fun i => (e i).summable, (hs R hR).congr fun i => (e i).tsum_eq.symm⟩
    refine .of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) this
    exact (mul_le_mul_of_nonneg_right (hn _ _) (by positivity)).trans_eq (by ring)
  have S1 (n) : Summable fun i => ‖p i n‖ := by simpa using (S 1 zero_le_one).prod_symm.prod_factor n
  suffices HasFPowerSeriesOnBall (fun z => ∑' i, c i * Complex.exp (l i z))
    (fun n => ∑' i, p i n : FormalMultilinearSeries ℂ V ℂ) 0 ⊤ from this.analyticAt_of_mem (by simp)
  refine ⟨(FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun R => ?_).ge, by simp, fun {y} _ => ?_⟩
  · refine .of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (S R R.2).prod_symm.prod
    show _ ≤ ∑' i, ‖p i n‖ * (R : ℝ) ^ n
    rw [tsum_mul_right]; gcongr; exact norm_tsum_le_tsum_norm (S1 n)
  · have T : Summable fun x : I × ℕ => p x.1 x.2 fun _ => y :=
      (S ‖y‖ (norm_nonneg _)).of_norm_bounded fun x => by simpa using (p x.1 x.2).le_opNorm fun _ => y
    have := T.hasSum.prod_fiberwise (g := fun i => c i * Complex.exp (l i y)) fun i => by
      simp only [hp, Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp (l i y)).mul_left (c i)
    rw [zero_add, this.tsum_eq]
    exact ((Equiv.prodComm ℕ I).hasSum_iff.2 T.hasSum).prod_fiberwise fun n =>
      ContinuousMultilinearMap.hasSum_eval (S1 n).of_norm.hasSum fun _ => y

theorem summable_gauss [NormedSpace ℝ V] [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] {δ : ℝ}
    (hδ : 0 < δ) (R : ℝ) : Summable fun a : L => Real.exp (-δ * ‖a‖ ^ 2 + R * ‖a‖) := by
  set n := Module.finrank ℤ L + 1
  refine ((ZLattice.summable_norm_pow_inv L n (Nat.lt_succ_self _)).mul_left
    (Real.exp ((R + 1) ^ 2 / (4 * δ)) * n !)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with a ha
  have h0 := norm_pos_iff.2 ha
  generalize ‖a‖ = x at *
  calc _ ≤ Real.exp ((R + 1) ^ 2 / (4 * δ)) / Real.exp x := by
        rw [← Real.exp_sub, Real.norm_of_nonneg (by positivity), Real.exp_le_exp, le_sub_iff_add_le,
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (R + 1 - 2 * δ * x)]
    _ ≤ Real.exp ((R + 1) ^ 2 / (4 * δ)) / (x ^ n / n !) := by gcongr; exact Real.pow_div_factorial_le_exp _ h0.le _
    _ = _ := by rw [inv_pow]; field_simp

end ArtinSoluble.Z.K.Th
