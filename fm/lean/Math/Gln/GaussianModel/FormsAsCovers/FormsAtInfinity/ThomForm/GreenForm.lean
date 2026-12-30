import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.SmoothedSource

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology

variable {n : ℕ} {F : Forms n} {x : Point n}

def term (a : ℕ × ℕ) : FormOperator n := S (scale (a.1 + 1)) * (flatten * small a.2)

def remainder (i : ℕ) : FormOperator n := total fun l => term (i, i + l) + term (i + l + 1, i)

theorem rate_add (j k) : rate (j + k) = rate j * rate k := pow_add ..

theorem gain_le (k l) : |(scale (k + l + 1) / scale k) ^ 2 * rate k| ≤ rate (k + l) := by
  have : scale (k + l + 1) / scale k = 2⁻¹ ^ (l + 1) := by rw [div_eq_iff (scale_ne k), scale, scale]; ring
  rw [this, abs_of_pos (mul_pos (by positivity) (rate_pos k)), rate_add, mul_comm, pow_right_comm]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (by norm_num) (by norm_num) l.le_succ).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) l)) (rate_pos k).le

theorem eventually_far {U : ℕ → Forms n} {c} (u : U ∈ strong n scale c) :
    ∃ C, ∀ M, ∀ x ∈ dom n, yAt x = 0 → C < 2 ^ M * rho x → ∀ k ≥ M, value x (U k) = 0 :=
  (strong_far u scale_pos).imp fun C h M x hx y l k g => value_zero (h k x hx y (l.trans_le (by
    have := rho_nonneg x
    rw [scale, inv_pow, inv_inv]; gcongr; norm_num)))

variable [NeZero n]

theorem term_maps : (fun a : ℕ × ℕ => term (a.1, a.1 + a.2)) ∈ maps n (fun a => scale a.1) (fun a => rate a.1 * rate a.2) ∧
    (fun a : ℕ × ℕ => term (a.1 + a.2 + 1, a.1)) ∈ maps n (fun a => scale a.1) fun a => rate a.1 * rate a.2 := by
  have m (a : ℕ × ℕ) := scale_mem a.1
  have p := maps_smooth m (mapsWeakToStrong_S (n := n) m fun a => scale_succ a.1) (maps_reindex small_maps fun a : ℕ × ℕ => a.1 + a.2)
    fun _ => scale_le le_self_add
  have q := maps_S (R := fun a : ℕ × ℕ => scale (a.1 + a.2 + 1 + 1)) m (fun a => by rw [scale_succ]; exact scale_le (by omega))
    (maps_reindex (maps_flatten (small_maps (n := n)) scale_pos) Prod.fst)
  refine ⟨by simpa only [rate_add, term] using p, maps_mono q 1 fun a => (gain_le a.1 (a.2 + 1)).trans ?_⟩
  rw [one_mul, ← rate_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem remainder_spec : (∀ i (F : Forms n), Sums (fun l => term (i, i + l) F + term (i + l + 1, i) F) (remainder i F)) ∧
    remainder ∈ maps n scale rate := by
  simpa only [Pi.add_apply, LinearMap.add_apply, ← remainder.eq_1] using
    maps_total (r := scale) (c := rate) summable_rate scale_ne (add_mem (term_maps (n := n)).1 term_maps.2)

theorem remainder_good (i) : remainder i ∈ good n ((n - 1 : ℕ) - 1, (n - 1 : ℕ) - 1) :=
  have t (a) : term a ∈ good n ((n - 1 : ℕ) - 1, (n - 1 : ℕ) - 1) := good_mul (S_good _) (small_good _) (by simp; ring)
  sum_good (A := fun l => term (i, i + l) + term (i + l + 1, i)) (remainder_spec.1 i) fun _ => add_mem (t _) (t _)

omit [NeZero n] in
theorem d_one_d_two_mem_strong {κ : Type} {r c : κ → ℝ} {A} (m : ∀ k, r k ∈ Set.Ioc 0 1) (a : A ∈ maps n r c) (F) :
    (fun k => d₁ (d₂ (A k F))) ∈ strong n r c := (d₁_keeps m).1 _ ((d₂_keeps m).1 _ (maps_apply a F))

theorem IsFlat.green_limit (f : IsFlat F) (hx : x ∈ dom n) (y : yAt x = 0) (z : 0 < rho x) :
    Tendsto (fun M => value x (source F + d₁ (d₂ (∑ k ∈ range (M + 1), (kappa k F + remainder k F))))) atTop (𝓝 0) := by
  let φ := value x ∘ₗ d₁ ∘ₗ d₂
  have s {A : ℕ × ℕ → FormOperator n} (a : A ∈ maps n (fun a => scale a.1) fun a => rate a.1 * rate a.2) : Summable fun a => φ (A a F) := by
    obtain ⟨C, -, l⟩ := strong_value (d_one_d_two_mem_strong (fun _ => scale_mem _) a F) (fun _ => scale_pos _) hx y z
    exact ((summable_rate.mul_of_nonneg summable_rate (rate_pos · |>.le) (rate_pos · |>.le)).abs.mul_left C).of_norm_bounded l
  obtain ⟨u, hu⟩ := s term_maps.1
  obtain ⟨v, hv⟩ := s term_maps.2
  have r : HasSum (fun i => φ (remainder i F)) (u + v) := (hu.add hv).prod_fiberwise fun i => by
    simpa only [map_add, φ, LinearMap.comp_apply] using (((remainder_spec.1 i F).op (ops_le d₂_mem)).op (ops_le d₁_mem)).value hx
  let e : ℕ × ℕ ⊕ ℕ × ℕ ≃ ℕ × ℕ := ⟨Sum.elim (fun a => (a.1, a.1 + a.2)) fun a => (a.1 + a.2 + 1, a.1),
    fun a => if a.1 ≤ a.2 then .inl (a.1, a.2 - a.1) else .inr (a.2, a.1 - a.2 - 1), by rintro (a | a) <;> grind, fun a => by grind⟩
  have t (g : ℕ × ℕ → ExteriorFockSpace (Idx n)) (a : HasSum (fun a : ℕ × ℕ => g (a.1, a.1 + a.2)) u)
    (b : HasSum (fun a : ℕ × ℕ => g (a.1 + a.2 + 1, a.1)) v) : HasSum g (u + v) := e.hasSum_iff.1 (HasSum.sum a b)
  replace t := t (fun a => φ (term a F)) hu hv
  replace t := Tendsto.comp t (tendsto_atTop_finset_of_monotone (f := fun M => range (M + 1) ×ˢ range (M + 1))
    (fun _ _ _ => by dsimp only; gcongr) fun a => ⟨a.1 + a.2, by simp⟩)
  have small {r : (Σ M, Fin (M + 1)) → ℝ} (U : ℕ → ℕ → Forms n) (p : ∀ a, 0 < r a)
      (u : (fun a : Σ M, Fin (M + 1) => U a.1 a.2) ∈ strong n r fun a => rate a.1) :
      Tendsto (fun M => ∑ k ∈ range (M + 1), value x (U M k)) atTop (𝓝 0) := by
    obtain ⟨C, -, l⟩ := strong_value u p hx y z
    have a := tendsto_self_mul_const_pow_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)
    refine squeeze_zero_norm (fun M => norm_sum_le_of_le _ (n := fun _ => C * |rate M|) fun k m => l ⟨M, k, mem_range.1 m⟩) ?_
    convert (a.add summable_rate.tendsto_atTop_zero).const_mul C using 2 with M <;> simp [abs_of_pos (rate_pos _)]
    unfold rate; ring
  have m (a : Σ M, Fin (M + 1)) := scale_mem a.2
  have l (a : Σ M, Fin (M + 1)) := scale_le a.2.2.le
  have e₁ := small (fun M k => d₁ (d₂ (K (scale (M + 1)) (flatten (Thom.small k F))))) (fun a => (m a).1) (by
    refine d_one_d_two_mem_strong m (maps_mono (maps_K m l (maps_reindex (maps_flatten small_maps scale_pos) _)) 1 fun a => ?_) F
    simpa only [one_mul, Nat.add_sub_cancel' a.2.is_le] using gain_le a.2 (a.1 - a.2))
  have e₂ := small (fun M k => error (S (scale (k + 1))) (M + 1) F) (fun a => (m a).1) (by
    refine maps_apply (maps_mono (error_maps m (mapsWeakToStrong_S m fun a => scale_succ a.2) (·.1 + 1) l) 1 fun a => ?_) F
    rw [one_mul, abs_of_pos (scale_pos _)]
    exact (scale_le a.1.le_succ).2.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
  have k := keeps_K (n := n) (R := scale) scale_mem fun _ => scale_le le_rfl
  have w (e) := maps_mono (c' := 1) (maps_flatten (leak_remainder_mem_maps_scale (n := n) e) scale_pos) 1
    fun k => by simpa [abs_of_pos (scale_pos k)] using (scale_mem k).2
  have d := keeps_d₂ (n := n) scale_mem
  obtain ⟨C, far⟩ := eventually_far (maps_apply (sub_mem thomAt_maps (add_mem ((keeps_d₁ scale_mem).maps (k.maps (w false)))
    (sub_mem (d.maps (k.maps (w true))) (k.maps (d.maps (w true)))))) F)
  have lim := ((((source_spec.1 F).tendsto hx).const_sub (value x (source F))).add
    ((r.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub t)).sub (e₁.add e₂)
  simp only [sub_self, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const z).eventually_gt_atTop C] with M g
  replace far := far M x hx y g (M + 1) M.le_succ
  have p : (P 1 : FormOperator n) = 1 - hat (K (scale (M + 1))) - ∑ j ∈ range (M + 1), hat (S (scale (j + 1))) := by
    simp only [hat_K, hat_S, scale_succ]; rw [sum_range_sub fun j => (P (scale j) : FormOperator n)]; simp
  have a := onGraph_value y (f.pieces_eq hx.2 M)
  have b {B : FormOperator n} (m : B ∈ made n) := onGraph_value y (f.hat_pieces hx.2 (made_ideal m) M)
  rw [← map_sum (P 1), ← pieces, p]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.one_apply, map_sub, map_sum (value x), a, b (K_made _), b (S_made _)]
  simp only [Pi.sub_apply, Pi.add_apply, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub, map_add,
    onGraph_value y (onGraph_flatten hx.2 _)] at far
  simp only [Function.comp, sum_product, φ, LinearMap.comp_apply, term, pieces, map_sum, map_add, sum_add_distrib, error.eq_1 (K _),
    LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub]
  linear_combination (norm := abel) -far

theorem IsFlat.green (f : IsFlat F) : ∃ C, ∀ M, ∀ x ∈ dom n, yAt x = 0 → C < 2 ^ M * rho x →
    value x (source F + d₁ (d₂ (potentialAt M F - potentialAt 0 F + ∑ k ∈ range M, remainder k F))) = 0 := by
  obtain ⟨C, c⟩ := eventually_far (d_one_d_two_mem_strong scale_mem kappa_maps F)
  obtain ⟨D, d⟩ := eventually_far (d_one_d_two_mem_strong scale_mem remainder_spec.2 F)
  refine ⟨max (max C D) 0, fun M x hx y l => ?_⟩
  simp only [max_lt_iff] at l
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (f.green_limit hx y (pos_of_mul_pos_right l.2 (by positivity)))
  filter_upwards [eventually_ge_atTop M] with N g
  rw [← sum_range_sub fun k => potentialAt k F, ← sum_add_distrib]
  simp only [← f.kappa_eq, map_add, map_sum]
  refine congrArg _ (sum_subset (range_subset_range.2 (by omega)) fun k _ m => ?_)
  rw [c M x hx y l.1.1 k (by simpa using m), d M x hx y l.1.2 k (by simpa using m), add_zero]

end FormsAsCovers.Infinity.Thom
