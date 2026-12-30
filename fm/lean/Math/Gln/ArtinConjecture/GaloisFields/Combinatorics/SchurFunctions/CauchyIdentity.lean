import Gln.Functoriality.SmallRank.LFunctions.Asai.LittlewoodIdentity
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.WeightExtension
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
namespace ArtinGaloisProofs.TruncatedCauchyIdentity
open SymplecticTransfer WhittakerFunctionals RankinSelbergTheory CMBaseChange

theorem jacobiTrudi_add_one {n : ℕ} (μ : Dom (n + 1)) (z : Fin (n + 1) → ℂ) :
    JT (fun i => μ.1 i + 1) z = (∏ i, z i) * JT μ.1 z := by
  have nz : ∀ w : Fin (n + 1) → ℂ, (∀ i, w i ≠ 0) →
      JT (fun i => μ.1 i + 1) w = (∏ i, w i) * JT μ.1 w := fun w h0 => by
    have e1 := schur_eq_jacobiTrudi (shiftD μ).2.1 (Dom.nonneg (shiftD μ)) h0
    have e2 := schur_eq_jacobiTrudi μ.2.1 (Dom.nonneg μ) h0
    have e3 := ArtinGaloisProofs.CauchyIdentityIntegerWeights.schur_sh μ.1 w h0
    change schur (fun i => μ.1 i + 1) w = JT (fun i => μ.1 i + 1) w at e1
    rw [← e1, ← e2, e3]
  have c : Continuous fun w : Fin (n + 1) → ℂ => JT (fun i => μ.1 i + 1) w - (∏ i, w i) * JT μ.1 w :=
    (continuous_JT _).sub ((continuous_finsetProd _ fun i _ => continuous_apply i).mul (continuous_JT _))
  have tt : Tendsto (fun t : ℂ => fun i => z i + t) (𝓝[≠] 0) (𝓝 z) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have g : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, z i + t ≠ 0 := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hy : z i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [hy] using ht
    · have : Tendsto (fun t : ℂ => z i + t) (𝓝[≠] 0) (𝓝 (z i)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      exact this.eventually_ne hy
  have l1 := (c.tendsto z).comp tt
  have l2 : Tendsto ((fun w : Fin (n + 1) → ℂ => JT (fun i => μ.1 i + 1) w - (∏ i, w i) * JT μ.1 w) ∘
      fun t : ℂ => fun i => z i + t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (g.mono fun t ht => (sub_eq_zero.2 (nz _ ht)).symm)
  exact sub_eq_zero.1 (tendsto_nhds_unique l1 l2)

theorem cauchy_all {n m : ℕ} (t : Fin n → ℂ) {y : Fin m → ℂ} (h : ∀ a i, ‖t a * y i‖ < 1) :
    HasSum (fun μ : Dom m => JT μ.1 t * JT μ.1 y) (∏ a, ∏ i, (1 - t a * y i))⁻¹ := by
  have h1 : ‖t‖ * ‖y‖ < 1 := by
    rcases (norm_nonneg t).eq_or_lt with e | e
    · simp [← e]
    rw [mul_comm, ← lt_div_iff₀ e]
    refine (pi_norm_lt_iff (by positivity)).2 fun i => ?_
    have := (pi_norm_lt_iff one_pos).2 (show ∀ a, ‖(y i • t) a‖ < 1 from fun a => by simpa [mul_comm] using h a i)
    rwa [norm_smul, ← lt_div_iff₀ e] at this
  obtain ⟨d, d0, hd⟩ : ∃ d > (0 : ℝ), (‖t‖ + d) * (‖y‖ + 2 * d) < 1 := by
    have c : Tendsto (fun d : ℝ => (‖t‖ + d) * (‖y‖ + 2 * d)) (𝓝[>] 0) (𝓝 (‖t‖ * ‖y‖)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨d, a, b⟩ := ((c.eventually_lt_const h1).and self_mem_nhdsWithin).exists
    exact ⟨d, b, a⟩
  obtain ⟨C, C0, hC⟩ := norm_JT_le_mul_prod_pow m n (norm_nonneg t) (lt_add_of_pos_right _ d0)
  obtain ⟨D, D0, hD⟩ := norm_JT_le_mul_prod_pow m m (r := ‖y‖ + d) (r' := ‖y‖ + 2 * d) (by positivity) (by linarith)
  set q := (‖t‖ + d) * (‖y‖ + 2 * d) with hq
  have q0 : 0 ≤ q := by positivity
  have su : Summable fun μ : Dom m => C * D * ∏ i, q ^ (μ.1 i).toNat := by
    have := (sum_pi m (fun _ l => ((q : ℝ) : ℂ) ^ l) fun _ => by
      simpa [abs_of_nonneg q0] using summable_geometric_of_lt_one q0 hd).1.comp_injective
      (i := fun (μ : Dom m) i => (μ.1 i).toNat) fun μ ν e => Subtype.ext (funext fun i => by
        have := congrFun e i; have := μ.nonneg i; have := ν.nonneg i; simp only at *; omega)
    refine (this.congr fun μ => ?_).mul_left _
    simp only [Function.comp, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg q0]
  have bd : ∀ (μ : Dom m) z, z ∈ {z : Fin m → ℂ | ‖z‖ ≤ ‖y‖ + d} →
      ‖JT μ.1 t * JT μ.1 z‖ ≤ C * D * ∏ i, q ^ (μ.1 i).toNat := fun μ z hz => by
    rw [norm_mul]
    refine (mul_le_mul (hC μ t le_rfl) (hD μ z hz) (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [hq, mul_pow, prod_mul_distrib]; ring
  have nb : {z : Fin m → ℂ | ‖z‖ ≤ ‖y‖ + d} ∈ 𝓝 y :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_of_pos_right _ d0))
  have c1 := (continuousOn_tsum (s := {z | ‖z‖ ≤ ‖y‖ + d})
    (fun μ : Dom m => (continuous_const.mul (continuous_JT μ.1)).continuousOn) su bd).continuousAt nb
  have sm : Summable fun μ : Dom m => JT μ.1 t * JT μ.1 y := .of_norm_bounded su (bd · y (mem_of_mem_nhds nb))
  have c2 : ContinuousAt (fun y : Fin m → ℂ => (∏ a, ∏ i, (1 - t a * y i))⁻¹) y :=
    ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop))
      (prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ => one_sub_ne (h a i))
  have tt : Tendsto (fun s : ℂ => fun i => y i + s) (𝓝[≠] 0) (𝓝 y) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have g : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, y i + s ≠ 0 := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hy : y i = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [hy] using hs
    · have : Tendsto (fun s : ℂ => y i + s) (𝓝[≠] 0) (𝓝 (y i)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      exact this.eventually_ne hy
  rw [← tendsto_nhds_unique_of_eventuallyEq (c1.tendsto.comp tt) (c2.tendsto.comp tt) ?_]
  · exact sm.hasSum
  filter_upwards [tt.eventually nb, g] with x u1 u2
  refine (cauchy_identity_jacobiTrudi t (fun a i => ?_) u2).tsum_eq
  rw [norm_mul]
  exact (mul_le_mul ((norm_le_pi_norm t a).trans (le_add_of_nonneg_right d0.le))
    (((norm_le_pi_norm _ i).trans u1).trans (by linarith)) (norm_nonneg _) (by positivity)).trans_lt hd

end ArtinGaloisProofs.TruncatedCauchyIdentity
