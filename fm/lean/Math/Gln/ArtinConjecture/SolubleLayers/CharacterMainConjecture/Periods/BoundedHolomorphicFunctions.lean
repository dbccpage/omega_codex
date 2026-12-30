import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscHolomorphic
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Holomorphic
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂.HolExp
open Filter Topology Disc
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] {y : Chars p σ → ℂ_[p]} {f : ℕ → Chars p σ → ℂ_[p]}

variable (p σ) in
def bd : Subalgebra ℂ_[p] (Chars p σ → ℂ_[p]) where
  carrier := {y | ∃ a : MvPowerSeries σ ℂ_[p], Bdd a ∧ ∀ ξ, y ξ = ev a ξ}
  algebraMap_mem' c := ⟨.C c, ⟨‖c‖, fun m => by classical rw [MvPowerSeries.coeff_C]; split_ifs <;> simp⟩, by simp⟩
  add_mem' := fun ⟨a, ⟨M, h⟩, e⟩ ⟨b, ⟨N, k⟩, f⟩ =>
    ⟨a + b, ⟨M + N, fun m => norm_add_le_of_le (h m) (k m)⟩, fun ξ => by rw [add_ev ⟨M, h⟩ ⟨N, k⟩, Pi.add_apply, e, f]⟩
  mul_mem' := fun ⟨a, ⟨M, h⟩, e⟩ ⟨b, ⟨N, k⟩, f⟩ => ⟨a * b, ⟨|M * N|, fun m => by
    classical rw [MvPowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (abs_nonneg _) fun _ _ => (norm_mul_le_of_le (h _) (k _)).trans (le_abs_self _)⟩,
    fun ξ => by rw [mul_ev ⟨M, h⟩ ⟨N, k⟩, Pi.mul_apply, e, f]⟩

theorem bd_sum {ι : Type} {s : Finset ι} {f : ι → Chars p σ → ℂ_[p]} (h : ∀ i, f i ∈ bd p σ) : (fun ξ => ∑ i ∈ s, f i ξ) ∈ bd p σ :=
  Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem bd_mul {z} (h : y ∈ bd p σ) (k : z ∈ bd p σ) : (fun ξ => y ξ * z ξ) ∈ bd p σ := mul_mem h k
theorem bd_const (c) : (fun _ => c) ∈ bd p σ := (bd p σ).algebraMap_mem c

theorem bd_lim (m : ∀ n, f n ∈ bd p σ) (h : TendstoUniformly f y atTop) : y ∈ bd p σ := by
  choose a b e using m
  have c : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m, ‖(a n).coeff m - (a N).coeff m‖ ≤ ε := fun ε ε0 =>
    (Metric.uniformCauchySeqOn_iff.1 (tendstoUniformlyOn_univ.2 h).uniformCauchySeqOn ε ε0).imp fun N k n l =>
      norm_coeff_le (p := p) (a := a n - a N) ⟨_, fun m => norm_sub_le_of_le ((b n).choose_spec m) ((b N).choose_spec m)⟩ fun ξ => by
        rw [ev_sub (b n) (b N), ← e, ← e, ← dist_eq_norm]; exact (k n l N le_rfl ξ trivial).le
  choose A hA using fun m => cauchySeq_tendsto_of_complete (u := fun n => (a n).coeff m) (Metric.cauchySeq_iff'.2 fun ε ε0 =>
    (c _ (half_pos ε0)).imp fun N k n l => by rw [dist_eq_norm]; linarith [k n l m])
  obtain ⟨N, k⟩ := c 1 one_pos
  obtain ⟨M, hM⟩ := b N
  have l : ∀ n m, ‖(a (n + N)).coeff m‖ ≤ 1 + M := fun n m => by simpa using norm_add_le_of_le (k (n + N) (by omega) m) (hM m)
  have t := fun m => (hA m).comp (tendsto_add_atTop_nat N)
  refine ⟨A, ⟨_, fun m => le_of_tendsto' (t m).norm (l · m)⟩, fun ξ => tendsto_nhds_unique ((h.tendsto_at ξ).comp (tendsto_add_atTop_nat N)) ?_⟩
  exact (tendsto_ev (b := A) l t ξ).congr fun n => (e _ ξ).symm

theorem bd_geom (m : ∀ n, f n ∈ bd p σ) {C} (h : ∀ ξ n, ‖y ξ - f n ξ‖ ≤ ‖(p : Qp p)‖ ^ n * C) : y ∈ bd p σ :=
  bd_lim m (Metric.tendstoUniformly_iff.2 fun ε ε0 =>
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Log.norm_p_lt (p := p))).mul_const C).eventually_lt_const
      ((zero_mul C).trans_lt ε0)).mono fun n l ξ => (dist_eq_norm _ _).trans_lt ((h ξ n).trans_lt l))

theorem bd_inv (m : y ∈ bd p σ) (h : ∀ ξ, ‖y ξ - 1‖ ≤ ‖(p : Qp p)‖) : (∀ ξ, y ξ ≠ 0) ∧ (fun ξ => (y ξ)⁻¹) ∈ bd p σ := by
  have n := fun ξ => L.Pow.norm_of_sub_one ((h ξ).trans_lt Log.norm_p_lt)
  have z := fun ξ => norm_ne_zero_iff.1 ((n ξ).trans_ne one_ne_zero)
  refine ⟨z, bd_geom (f := fun N ξ => ∑ i ∈ .range N, (1 - y ξ) ^ i) (C := 1) (fun N => bd_sum (pow_mem (sub_mem (one_mem _) m))) fun ξ N => ?_⟩
  have g := mul_neg_geom_sum (1 - y ξ) N
  rw [sub_sub_cancel] at g
  rw [mul_one, ← one_mul ‖_ - _‖, ← n ξ, ← norm_mul, mul_sub, g, mul_inv_cancel₀ (z ξ), sub_sub_cancel, norm_pow, norm_sub_rev]
  gcongr; exact h ξ

structure Inner (η : Chars p σ → Chars p σ) : Prop where
  mem : ∀ v, (fun ξ => toPadicComplex₂ (η ξ v : Qp p)) ∈ bd p σ
  le : ∃ r, 0 < r ∧ r < 1 ∧ ∀ ξ i, ‖coord (η ξ) i‖ ≤ r

variable {η : Chars p σ → Chars p σ}

theorem Inner.mul (h : Inner η) (θ : Chars p σ) : Inner (θ * η ·) := by
  obtain ⟨r, -, r1, l⟩ := h.le
  obtain ⟨t, t0, t1, k, -⟩ := PolydiscHolomorphic.exists_radius θ θ
  exact ⟨fun v => by simpa only [ContinuousMonoidHom.mul_apply, Units.val_mul, map_mul] using bd_mul (bd_const _) (h.mem v),
    max t r, lt_max_of_lt_left t0, max_lt t1 r1, fun ξ i => L.Pow.mul_sub_one_le (max_lt t1 r1).le (le_max_of_le_left (k i)) (le_max_of_le_right (l ξ i))⟩

theorem Inner.small (h : Inner η) : ∀ᶠ m : ℕ in atTop, ∀ ξ v, ‖(η ξ v : Qp p) ^ p ^ m - 1‖ < (p : ℝ)⁻¹ := by
  obtain ⟨r, r0, r1, l⟩ := h.le
  have p0 := L.Pow.inv_p_pos p
  refine (L.Pow.eventually_pow p (Qp p) r1 (half_pos p0)).mono fun m k ξ v => (k _ ?_).trans_lt (half_lt_self p0)
  refine dense_ofNat.induction_on v (isClosed_le ((Units.continuous_val.comp (map_continuous (η ξ))).sub continuous_const).norm continuous_const) fun n => ?_
  rw [apply_ofNat]
  exact Finset.prod_induction _ (fun x : Qp p => ‖x - 1‖ ≤ r) (fun _ _ => L.Pow.mul_sub_one_le r1.le) (by simpa using r0.le)
    fun i _ => L.Pow.pow_sub_one_le r1.le (by simpa using l ξ i) _

theorem Inner.log (h : Inner η) (v) : (fun ξ => toPadicComplex₂ (padicLogarithm (η ξ v : Qp p))) ∈ bd p σ := by
  obtain ⟨m, k⟩ := h.small.exists
  refine bd_lim (f := fun n ξ => toPadicComplex₂ ((n.factorial : ℚ_[p])⁻¹ • ((η ξ v : Qp p) ^ n.factorial - 1))) (fun n => ?_)
    (Metric.tendstoUniformly_iff.2 fun ε ε0 => ?_)
  · simp only [Algebra.smul_def, map_mul, map_sub, map_pow, map_one]
    exact bd_mul (bd_const _) (sub_mem (pow_mem (h.mem v) _) (one_mem _))
  · refine (Metric.tendstoUniformlyOn_iff.1 (L.HasLog.tendstoUniformlyOn p (Qp p) (NeZero.ne (p ^ m))) ε ε0).mono fun n l ξ => ?_
    rw [dist_eq_norm, ← map_sub, norm_toCp_eq, ← dist_eq_norm]
    simpa using l _ (k ξ v).le

theorem holOn_of_isIwasawa {y : Chars p σ → Qp p} (h : IsIwasawa y) : HolOn .univ fun ξ => toPadicComplex₂ (y ξ) := by
  obtain ⟨a, E, _, h, b, rfl⟩ := h
  refine holOn_congr (holOn_ev (a := a.map toPadicComplex₂) (b.imp fun _ l m => (norm_toCp_eq _).trans_le (l m))) fun ξ _ => ?_
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := .range (coord ξ)) fun x _ => Algebra.IsIntegral.isIntegral x
  let F := E ⊔ .adjoin ℚ_[p] (.range (coord ξ))
  have : FiniteDimensional ℚ_[p] F.toSubalgebra.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[p] F)
  obtain ⟨x, -, (s : HasSum _ x)⟩ := cauchySeq_tendsto_of_isComplete F.toSubalgebra.toSubmodule.complete_of_finiteDimensional
    (fun t => F.sum_mem (t := t) (f := fun m => a.coeff m * mon (Qp p) ξ m) fun m _ => F.mul_mem ((le_sup_left : E ≤ F) (h m)) (F.prod_mem fun i _ =>
      pow_mem ((le_sup_right : _ ≤ F) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)) _)) (cauchySeq_finset_of_summable_norm (summable_norm b ξ))
  rw [ev_eq, ev_eq, s.summable.map_tsum toPadicComplex₂ (continuous_algebraMap _ _)]
  simp only [mon, map_mul, map_prod, map_pow, MvPowerSeries.coeff_map, Algebra.algebraMap_self_apply]

theorem holOn_of_inner {X} (h : ∀ η, Inner η → (∀ z : Chars p σ → ℂ_[p], HolOn .univ z → (fun ξ => z (η ξ)) ∈ bd p σ) →
    ∃ f ∈ bd p σ, ∀ ξ, η ξ ∈ X → y (η ξ) = f ξ) : HolOn X y := holOn_iff.2 fun u u0 u1 => by
  have l : ∀ (ξ : Chars p σ) i, ‖(u • coord ξ) i‖ ≤ ‖u‖ := fun ξ i => (norm_mul u _).trans_le (mul_le_of_le_one_right u0.le (coord_lt ξ i).le)
  choose η e un using fun ξ => unique_char _ fun i => (l ξ i).trans_lt u1
  have k : ∀ z : Chars p σ → ℂ_[p], HolOn .univ z → (fun ξ => z (η ξ)) ∈ bd p σ := fun z h =>
    (holOn_iff.1 h u u0 u1).imp fun a h => ⟨h.1, fun ξ => h.2 _ trivial ξ (e ξ)⟩
  obtain ⟨f, ⟨a, b, v⟩, w⟩ := h η ⟨fun v => k _ (holOn_apply v), _, u0, u1, fun ξ => by rw [e ξ]; exact l ξ⟩ k
  exact ⟨a, b, fun χ m ξ c => by obtain rfl := un ξ χ c; rw [w ξ m, v]⟩

end ArtinSoluble.P.DeRhamPeriods₂.HolExp
