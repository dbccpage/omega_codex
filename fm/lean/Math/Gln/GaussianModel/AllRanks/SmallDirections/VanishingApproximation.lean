import Gln.GaussianModel.AllRanks.SmallDirections.TranslationNorm

namespace Grand

open Real Filter Topology Scalar 𝔸
open scoped SchwartzMap

variable {n N : ℕ} {ε δ : ℝ}

theorem Scalar.bound_zoom (f : 𝓢(Euc (Fin n), ℂ)) (z : f 0 = 0) (p : 0 ≤ δ) (l : δ ≤ 1) (k : ℕ) :
    Schwartz.Bound k (fun u => δ * Schwartz.size (k + 1) f * (1 + ‖u‖)) fun u => f (δ • u) := by
  have b := (Schwartz.decays f (k + 1)).bound
  have := Schwartz.size_nonneg (k + 1) f
  refine ⟨b.smooth.comp (contDiff_const_smul δ), fun j h u => ?_⟩
  obtain rfl | o := eq_or_ne j 0
  · have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (x := 0) (y := δ • u) (fun _ _ => f.differentiableAt)
      (fun u _ => (norm_iteratedFDeriv_one f).ge.trans (b.le 1 (by simp) u)) trivial trivial
    simp [z, norm_smul, abs_of_nonneg p] at this ⊢; nlinarith
  grw [iteratedFDeriv_comp_const_smul δ (f.smooth j), norm_smul, b.le j (by omega), norm_of_nonneg (by positivity), pow_le_of_le_one p l o, ← norm_nonneg u]; simp

theorem Test.eventually_zoom (χ φ : Test (Fin n) ℂ) (zero : φ 0 = 0) (l : φ.level ∣ N) (level : χ.level ∣ N) (z : N ≠ 0)
    (supp : ∀ x, finite x ∉ lattice (Fin n) N → χ x = 0) (e : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ κ : Test (Fin n) ℂ, (∀ x, κ x = χ (vec (δ⁻¹ • real x) (finite x)) * φ x) → decay κ + decay (transform κ) ≤ ε := by
  obtain ⟨k, C, p, four⟩ := gauge_transform_le (Fin n) ℂ (n + 1)
  set m := max (n + 1) k
  set B := N ^ m * (2 ^ m * χ.seminorm (m + 1) * φ.seminorm (m + 1))
  filter_upwards [Ioc_mem_nhdsGT one_pos, ((Continuous.tendsto' (f := fun δ : ℝ => δ * B + C * B * √δ) (by fun_prop) 0 0
    (by simp)).eventually_le_const e).filter_mono nhdsWithin_le_nhds] with δ ⟨pos, le⟩ small κ val
  let a := idele (.mk0 δ pos.ne') 1
  set ψ := χ.mul (dilate a⁻¹ φ) with eq
  have lψ : ψ.level ∣ N := level_mul_dvd level ((level_dilate_dvd one_ne_zero (by simp [a]) (by simp [a]) φ).trans (by simpa))
  have gauge : ψ.gauge m ≤ δ * B := by
    have := χ.seminorm_nonneg (m + 1)
    have := φ.seminorm_nonneg (m + 1)
    refine (gauge_le lψ z (M := δ * (2 ^ m * χ.seminorm (m + 1) * φ.seminorm (m + 1))) (Decays.le fun y => ?_)).trans_eq (by ring)
    by_cases h : y ∈ lattice (Fin n) N
    · convert (((χ.decays (m + 1) y).of_le m.le_succ).smul (bound_zoom (φ.slice y) (((hasLevel_iff.2 ⟨z, l⟩).periodic (x := vec 0 y) (y := 0) rfl (by simpa)).trans zero) pos.le le m)).decays
        fun u => ?_ using 2
      · simp [eq, a, -val_idele, idele_smul]
      · grw [size_le_seminorm]; exact le_of_eq (by field)
    · simpa [eq, supp, h] using (Schwartz.Bound.const (V := Euc (Fin n)) m (0 : ℂ)).decays fun u => by simp; positivity
  obtain rfl : κ = dilate a ψ := ext fun x => by rw [val, eq, dilate_apply, mul_apply, dilate_apply, smul_smul, Units.inv_mul]; simp [a, -val_idele, idele_smul]
  refine le_trans ?_ small
  refine add_le_add (decay_le fun x => ?_) (decay_le fun x => ?_) <;> have := weight_pos x
  · grw [dilate_apply, norm_le_decay, weight_le_mul (y := x) (c := 1), one_rpow, one_mul, decay_le_seminorm, seminorm_le_gauge, ψ.gauge_mono (le_max_left _ k), gauge]
    simpa [a, real_smul, norm_smul, abs_of_pos pos] using le_mul_of_one_le_left (norm_nonneg (real x)) ((one_le_inv₀ pos).2 le)
  grw [transform_dilate, smul_apply, norm_smul, dilate_apply, norm_le_decay, weight_le_mul (y := x) (c := δ⁻¹), decay_le_seminorm, seminorm_le_gauge, four,
    ψ.gauge_mono (le_max_right (n + 1) k), gauge]
  · rw [rpow_add (by positivity), ← sqrt_eq_rpow, ← div_sqrt (x := δ)]; simp [a, inorm_idele, abs_of_pos pos, -div_sqrt]; exact le_of_eq (by field)
  · simpa [a, real_smul, norm_smul, abs_of_pos pos, mul_add, pos.ne'] using (one_le_inv₀ pos).2 le

theorem Test.exists_bump_at (u : Euc (Fin n)) (q : ℚ) (z : q ≠ 0) : ∃ f : 𝓢(Euc (Fin n), ℝ), HasCompactSupport (cell f 0 q) ∧ (∀ x, 0 ≤ cell f 0 q x) ∧
    (∀ᶠ x in 𝓝 (vec u 0), cell f 0 q x = 1) ∧ ∀ x ∈ tsupport (cell f 0 q), dist (real x) u ≤ 2 ∧ finite x ∈ lattice (Fin n) q := by
  let β : ContDiffBump u := ⟨1, 2, one_pos, one_lt_two⟩
  have c : IsCompact {x | dist (real x) u ≤ 2 ∧ finite x ∈ lattice (Fin n) q} :=
    (split (Fin n)).symm.isCompact_preimage.2 ((isCompact_closedBall u 2).prod isCompact_lattice)
  have s : tsupport (cell (β.hasCompactSupport.toSchwartzMap β.contDiff) 0 q) ⊆ _ := c.isClosed.closure_subset_iff.2 fun x h =>
    have m := not_not.1 (mt (cell_of_notMem _) h)
    ⟨le_of_not_ge fun l => h ((cell_of_mem _ z m).trans (β.zero_of_le_dist l)), by simpa using m⟩
  refine ⟨_, c.of_isClosed_subset isClosed_closure s, fun x => by rw [cell_apply _ _ z]; split_ifs; exacts [β.nonneg, le_rfl], ?_, s⟩
  filter_upwards [(continuous_real.tendsto (vec u 0)).eventually β.eventuallyEq_one,
    (continuous_finite.tendsto (vec u 0)).eventually_mem ((isOpen_lattice z).mem_nhds (zero_mem _))] with x a b
  exact (cell_of_mem _ z (by simpa)).trans a

theorem Test.exists_small_mul (φ : Test (Fin n) ℂ) (zero : φ 0 = 0) (l : φ.level ∣ N) (z : N ≠ 0) (e : 0 < ε) :
    ∃ χ : Test (Fin n) ℝ, χ.level ∣ N ∧ (∀ᶠ x in 𝓝 0, χ x = 1) ∧ decay (χ.mul φ) + decay (transform (χ.mul φ)) ≤ ε := by
  obtain ⟨f, -, -, one, -⟩ := exists_bump_at (n := n) 0 N (mod_cast z)
  have level := level_cell_dvd (N := N) f (zero_mem _) dvd_rfl
  obtain ⟨δ, p, h⟩ := (eventually_mem_nhdsWithin.and (eventually_zoom (toComplex (cell f 0 N)) φ zero l ((level_map_dvd ..).trans level) z
    (fun x h => by simp [cell_of_notMem, h]) e)).exists
  exact ⟨dilate (idele (.mk0 δ p.ne') 1) (cell f 0 N), (level_dilate_dvd one_ne_zero (by simp) (by simp) _).trans (by simpa),
    ((continuous_const_smul _).tendsto' 0 _ (smul_zero _)).eventually one, h _ fun x => by simp [-val_idele, idele_smul]⟩

theorem Test.exists_cutoff (φ : Test (Fin n) ℂ) (zero : φ 0 = 0) (l : φ.level ∣ N) (z : N ≠ 0) (e : 0 < ε) :
    ∃ κ : Test (Fin n) ℂ, κ.level ∣ N ∧ 0 ∉ tsupport κ ∧ decay (φ - κ) + decay (transform (φ - κ)) ≤ ε :=
  have ⟨χ, level, one, small⟩ := exists_small_mul φ zero l z e
  ⟨φ - χ.mul φ, level_sub_dvd l (level_mul_dvd level l), notMem_tsupport_iff_eventuallyEq.2 (one.mono fun x h => by simp [h]), by rwa [sub_sub_cancel]⟩

end Grand
