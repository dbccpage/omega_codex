import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open Bounded (spread)
open scoped Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {C : Set (GA n E)} {g h : GA n E} {r R B : ℝ} {a : E}

theorem nonneg_of_cube {z : Adele E} (m : z ∈ cube E r) : 0 ≤ r := (norm_nonneg _).trans m.1

theorem dilate_mul_mem_cube {z : Adele E} (m : z ∈ cube E r) (t : ℝ) : dilate E t * z ∈ cube E (r * t.exp) := by
  rw [← small_one] at *; exact Bounded.dilate_mul_mem m t

theorem shortest_le {ξ : Fin n → E} (ne : ξ ≠ 0) (m : ∀ j, (rat ξ ᵥ* g.1) j ∈ cube E r) : shortest g ≤ r :=
  csInf_le ⟨0, fun _ ⟨_, ne, m⟩ => (Function.ne_iff.1 ne).elim fun j _ => nonneg_of_cube (m j)⟩ ⟨ξ, ne, m⟩

theorem rat_single_vecMul (g : GA n E) (i j) : (rat (Pi.single i a) ᵥ* g.1) j = algebraMap E _ a * g i j := by
  simp [vecMul, dotProduct, Pi.single_apply, apply_ite (algebraMap E (Adele E))]

section
variable [NeZero n]

theorem le_shortest (l : ∀ (ξ : Fin n → E) r, ξ ≠ 0 → (∀ j, (rat ξ ᵥ* g.1) j ∈ cube E r) → B ≤ r) : B ≤ shortest g := by
  obtain ⟨N, k, ne, m⟩ := Volume.exists_multiple g
  exact le_csInf ⟨2 ^ k, Pi.single 0 N, by simpa, fun j => by rw [rat_single_vecMul, map_natCast]; exact m 0 j⟩ fun r ⟨ξ, ne, m⟩ => l ξ r ne m

theorem shortest_mul_le_of (ne : a ≠ 0) (p : 0 < B)
    (l : ∀ x r, (∀ j, x j ∈ cube E r) → ∀ j, algebraMap E _ a * (x ᵥ* h.1) j ∈ cube E (r * B)) (g) : shortest (g * h) ≤ shortest g * B :=
  (div_le_iff₀ p).1 <| le_shortest fun ξ r nz m => (div_le_iff₀ p).2 <| shortest_le (smul_ne_zero ne nz) fun j => by
    rw [show rat (a • ξ) = algebraMap E (Adele E) a • rat ξ from funext fun _ => map_mul (algebraMap E (Adele E)) .., smul_vecMul, Units.val_mul,
      ← vecMul_vecMul]
    exact l _ r m j

theorem shortest_mul_le (ne : a ≠ 0) (p : 0 < R) (m : ∀ i j, algebraMap E _ a * h i j ∈ cube E R) (g) : shortest (g * h) ≤ shortest g * (n * R) :=
  shortest_mul_le_of ne (mul_pos (Nat.cast_pos.2 (NeZero.pos n)) p) (fun x r l j => by
    rw [mul_left_comm r]
    convert Volume.dot_mem_cube l (m · j) using 1
    simp only [vecMul, dotProduct, Finset.mul_sum, mul_left_comm]) g

theorem shortest_torus {t : Fin n → ℝ} {i} (l : ∀ j, t i ≤ t j) : shortest (torus E t) = (t i).exp := by
  refine le_antisymm (shortest_le (ξ := Pi.single i 1) (by simp) fun j => ?_) (le_shortest fun ξ r ne m => ?_)
  · rw [rat_single_vecMul, coe_torus, diagonal_apply]
    split_ifs
    · simpa using dilate_mul_mem_cube (z := 1) (r := 1) ⟨by simp, one_mem _⟩ (t i)
    · exact ⟨by simp [Real.exp_nonneg], by simp⟩
  · obtain ⟨j, ne⟩ := Function.ne_iff.1 ne
    have := dilate_mul_mem_cube (m j) (-t j)
    rw [coe_torus, vecMul_diagonal, mul_comm (rat ξ j), dilate_neg, Units.inv_mul_cancel_left, Real.exp_neg] at this
    exact (Real.exp_le_exp.2 (l j)).trans ((one_le_div (Real.exp_pos _)).1 (not_lt.1 fun l => ne (eq_zero_of_mem_cube this l)))

theorem shortest_pos (g : GA n E) : 0 < shortest g := by
  obtain ⟨N, k, ne, m⟩ := Volume.exists_multiple g⁻¹
  have := shortest_mul_le (a := N) (R := 2 ^ k) (h := g⁻¹) (by simpa) (by positivity) (by simpa only [map_natCast]) g
  rw [mul_inv_cancel, ← torus_zero, shortest_torus (i := 0) fun _ => le_rfl] at this
  exact pos_of_mul_pos_left ((Real.exp_pos _).trans_le this) (by positivity)

theorem shortest_global_mul (γ) (g : GA n E) : shortest (global γ * g) = shortest g := by
  have (γ) (g : GA n E) : shortest g ≤ shortest (global γ * g) := le_shortest fun ξ r ne m =>
    shortest_le (ξ := ξ ᵥ* γ.1) (fun z => ne (by simpa [-coe_units_inv] using congr($z ᵥ* γ⁻¹.1))) (by rwa [← vecMul_global, vecMul_vecMul])
  exact le_antisymm (by simpa only [map_inv, inv_mul_cancel_left] using this γ⁻¹ (global γ * g)) (this ..)

theorem shortest_scale_mul (t) (g : GA n E) : shortest (scale t * g) = shortest g * t.exp := by
  have (t) (g : GA n E) : shortest (scale t * g) ≤ shortest g * t.exp := by
    rw [(commute_scale t g).eq]
    refine shortest_mul_le_of one_ne_zero t.exp_pos (fun x r m j => ?_) g
    rw [scale_eq_torus, coe_torus, vecMul_diagonal, map_one, one_mul, mul_comm (x j)]; exact dilate_mul_mem_cube (m j) t
  refine le_antisymm (this ..) ((le_div_iff₀ t.exp_pos).1 ?_)
  have := this (-t) (scale t * g)
  rwa [scale_neg, inv_mul_cancel_left, Real.exp_neg, ← div_eq_mul_inv] at this

theorem eventually_cube (p : 0 < r) : ∀ᶠ h : GA n E in 𝓝 1, ∀ i j, (h.1 - 1) i j ∈ cube E r :=
  eventually_all.2 fun i => eventually_all.2 fun j =>
    (((Units.continuous_val.fun_sub continuous_const).matrix_elem i j).tendsto' (1 : GA n E) 0 (by simp)).eventually_mem (cube_mem_nhds p)

theorem eventually_shortest (l : 1 < B) : ∀ᶠ h : GA n E in 𝓝 1, ∀ g, shortest (g * h) ≤ shortest g * B := by
  have p : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine (eventually_cube (div_pos (sub_pos.2 l) p)).mono fun h m => shortest_mul_le_of one_ne_zero (by positivity) fun x r l j => ?_
  have e : (x ᵥ* h.1) j = x j + (x ᵥ* (h.1 - 1)) j := by simp [vecMul_sub]
  rw [map_one, one_mul, e, show r * B = r + n * (r * ((B - 1) / n)) by field_simp; ring]
  have := Volume.dot_mem_cube l (m · j)
  simp only [← small_one] at *
  exact add_mem_small (l j) this

theorem continuous_shortest : Continuous (shortest (n := n) (E := E)) := by
  refine continuous_iff_continuousAt.2 fun g => tendsto_order.2 ⟨fun b l => ?_, fun b l => ?_⟩
  · obtain ⟨c, p, q⟩ := exists_between (max_lt l (shortest_pos g))
    rw [max_lt_iff] at p
    filter_upwards [((continuous_inv.mul_const g).tendsto' g 1 (by simp)).eventually (eventually_shortest ((one_lt_div p.2).2 q))] with h m
    have := m h
    rw [mul_inv_cancel_left, ← mul_div_assoc, le_div_iff₀ p.2] at this
    nlinarith [shortest_pos g]
  · obtain ⟨c, p, q⟩ := exists_between l
    filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually (eventually_shortest ((one_lt_div (shortest_pos g)).2 p))] with h m
    exact lt_of_le_of_lt (by simpa [mul_div_cancel₀ _ (shortest_pos g).ne'] using m g) q

end

theorem one_le_height (g : GA n E) : 1 ≤ height g := le_max_left ..
theorem height_pos (g : GA n E) : 0 < height g := one_pos.trans_le (one_le_height g)

theorem height_rank_zero (g : GA 0 E) : height g = 1 := by simp [height, Subsingleton.elim g 1]

@[simp] theorem height_global_mul (γ) (g : GA n E) : height (global γ * g) = height g := by
  cases n
  · simp only [height_rank_zero]
  · simp only [height, shortest_global_mul, map_mul, detRoot_global, one_mul]

@[simp] theorem height_scale_mul (t) (g : GA n E) : height (scale t * g) = height g := by
  cases n
  · simp only [height_rank_zero]
  · rw [height, shortest_scale_mul, map_mul, detRoot_scale, Real.exp_nat_mul, mul_pow, mul_comm, mul_div_mul_right _ _ (by positivity), height]

@[fun_prop] theorem continuous_height : Continuous (height (n := n) (E := E)) := by
  cases n
  · exact continuous_of_const fun _ _ => by simp only [height_rank_zero]
  · exact continuous_const.max (continuous_detRoot.div (continuous_shortest.pow _) fun g => (pow_pos (shortest_pos g) _).ne')

theorem height_le_mul (ne : a ≠ 0) (p : 0 < R) (m : ∀ i j, algebraMap E _ a * h i j ∈ cube E R) (o : 1 ≤ B) (l : (n * R) ^ n ≤ B * detRoot h) (g) :
    height g ≤ B * height (g * h) := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simpa only [height_rank_zero, mul_one]
  refine max_le (one_le_mul_of_one_le_of_one_le o (one_le_height _)) ?_
  have s := shortest_pos g
  have s' := shortest_pos (g * h)
  have d := detRoot_pos g
  grw [height, ← le_max_right]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), map_mul]
  grw [shortest_mul_le ne p m g, mul_pow, l]
  exact le_of_eq (by ring)

theorem exists_cube {Z : Set (Adele E)} (c : IsCompact Z) : ∃ a : E, a ≠ 0 ∧ ∃ R > 0, ∀ z ∈ Z, algebraMap E _ a * z ∈ cube E R := by
  obtain ⟨M, ne, B, p, h⟩ := Bounded.exists_scale c one_ne_zero
  exact ⟨M, by simpa, B * M, by positivity, fun z m => by
    rw [map_natCast, mul_comm _ z, ← small_one]; exact h z m _ _ (Bounded.natCast_mem_small M)⟩

theorem exists_entries (c : IsCompact C) : ∃ Z, IsCompact Z ∧ ∀ h ∈ C, ∀ i j, h i j ∈ Z :=
  ⟨_, isCompact_iUnion fun p : Fin n × Fin n => c.image (Units.continuous_val.matrix_elem p.1 p.2), fun h m i j => Set.mem_iUnion.2 ⟨(i, j), h, m, rfl⟩⟩

theorem height_compact (c : IsCompact C) : ∀ᶠ B in atTop, ∀ g, ∀ h ∈ C, height g ≤ B * height (g * h) := by
  obtain ⟨Z, z, e⟩ := exists_entries c
  obtain ⟨a, ne, R, p, m⟩ := exists_cube z
  obtain ⟨d, q, l⟩ := c.exists_forall_le' continuous_detRoot.continuousOn fun g _ => detRoot_pos g
  filter_upwards [eventually_ge_atTop 1, (tendsto_id.atTop_mul_const q).eventually_ge_atTop ((n * R) ^ n)] with B o b g h mem
  exact height_le_mul ne p (fun i j => m _ (e h mem i j)) o (b.trans (mul_le_mul_of_nonneg_left (l h mem) (zero_le_one.trans o))) g

theorem height_mul_compact (c : IsCompact C) : ∃ B, ∀ g, ∀ h ∈ C, height (g * h) ≤ B * height g :=
  (height_compact c.inv).exists.imp fun _ b g h m => by simpa using b (g * h) h⁻¹ (by simpa)

theorem det_mem_cube {M : Matrix (Fin n) (Fin n) (Adele E)} (m : ∀ i j, M i j ∈ cube E R) : M.det ∈ cube E (n.factorial * R ^ n) := by
  rw [det_apply]
  refine ⟨?_, sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => (m _ _).2) _⟩
  rw [map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => R ^ n) fun σ _ => ?_).trans (by simp [Fintype.card_perm])
  have : ‖arch (∏ i, M (σ i) i)‖ ≤ R ^ n := by
    rw [map_prod]
    exact (Finset.norm_prod_le ..).trans ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (m _ _).1).trans (by simp))
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e, -map_prod]

theorem exists_idele_cube : ∃ B > 0, ∀ x : Idele E, ∃ a : E, a ≠ 0 ∧ algebraMap E _ a * x.1 ∈ cube E (B * inorm x ^ (Module.finrank ℚ E : ℝ)⁻¹) := by
  obtain ⟨C, c, h⟩ := exists_compact E
  obtain ⟨a, ne, R, p, m⟩ := exists_cube (c.image Units.continuous_val)
  refine ⟨R, p, fun x => ?_⟩
  have q := inorm_pos x
  obtain ⟨b, o⟩ := h ((dilate E ((inorm x).log / Module.finrank ℚ E))⁻¹ * x) (by simp [mul_div_cancel₀, degree_ne_zero E, Real.exp_log q, q.ne'])
  refine ⟨a * b, by simpa, ?_⟩
  convert dilate_mul_mem_cube (m _ ⟨_, o, rfl⟩) ((inorm x).log / Module.finrank ℚ E) using 1
  · rw [Real.rpow_def_of_pos q, div_eq_mul_inv]
  · simp only [Units.val_mul, mul_assoc, mul_left_comm (dilate E _).1 (algebraMap E _ a), Units.mul_inv_cancel_left, map_mul, diag_val]; ring

variable (n E) in
theorem height_mul_small : ∃ K : ℕ, ∀ (h : GA n E) (a : E) (R : ℝ), a ≠ 0 → 2 ≤ R → (∀ i j, algebraMap E _ a * h i j ∈ cube E R) → R⁻¹ ≤ detNorm h →
    ∀ g, height (g * h) ≤ R ^ K * height g ∧ height g ≤ R ^ K * height (g * h) := by
  obtain ⟨B, p, idele⟩ := exists_idele_cube (E := E)
  have big (A : ℝ) (k : ℕ) : ∀ᶠ K : ℕ in atTop, ∀ R : ℝ, 2 ≤ R → A * R ^ k ≤ R ^ K := by
    obtain ⟨j, l⟩ := pow_unbounded_of_one_lt A one_lt_two
    filter_upwards [eventually_ge_atTop (j + k)] with K b R r
    grw [← pow_le_pow_right₀ (by linarith) b, pow_add, l]; gcongr
  obtain ⟨K, first, second⟩ := ((big ((n * B * n.factorial) ^ n * n.factorial) ((n + 1) * n + n)).and (big (n ^ n) (n + 1))).exists
  refine ⟨K, fun h a R ne r m d g => ?_⟩
  have o : 1 ≤ R := by linarith
  replace d : R⁻¹ ≤ detRoot h := le_of_pow_le_pow_left₀ (degree_ne_zero E) (detRoot_pos h).le
    ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ o) (degree_ne_zero E)).trans (d.trans (detRoot_pow h).ge))
  refine ⟨?_, height_le_mul ne (by positivity) m (one_le_pow₀ o) (by grw [← d, ← second R r]; exact le_of_eq (by field_simp; ring)) g⟩
  let k := Spectrum.centre (GaussianFoundations.Ideles.diag (.mk0 a ne)) * h
  have e : detRoot k = detRoot h := by simp [k, Spectrum.centre_diag]
  replace m (i j) : k i j ∈ cube E R := Set.mem_of_eq_of_mem (diagonal_mul (fun _ => algebraMap E (Adele E) a) h.1 i j) (m i j)
  rw [show height (g * h) = height (g * k) by rw [← mul_assoc, ← Spectrum.commute_centre, mul_assoc, Spectrum.centre_diag, height_global_mul]]
  clear_value k
  obtain ⟨b, nz, small⟩ := idele k⁻¹.det
  have l : detRoot k⁻¹ ≤ R := by rw [map_inv, e]; exact inv_le_of_inv_le₀ (by positivity) d
  have u : detRoot k ≤ n.factorial * R ^ n := le_of_pow_le_pow_left₀ (degree_ne_zero E) (by positivity)
    ((detRoot_pow k).trans_le (by simpa using! inorm_le (x := k.det) (det_mem_cube m) ∅))
  have := height_le_mul (h := k⁻¹) (R := B * R * (n.factorial * R ^ n)) (B := R ^ K) nz (by positivity) (fun i j => ?_) (one_le_pow₀ o) ?_ (g * k)
  · simpa
  · have : k⁻¹.1 = k⁻¹.1.det • k.1.adjugate := Units.inv_eq_of_mul_eq_one_right (by
      rw [Matrix.mul_smul, mul_adjugate, smul_smul, ← det_mul, Units.inv_mul, det_one, one_smul])
    rw [this, Matrix.smul_apply, smul_eq_mul, ← mul_assoc (algebraMap E _ b), adjugate_apply]
    refine Volume.mul_mem_cube (cube_mono (mul_le_mul_of_nonneg_left l p.le) small) (det_mem_cube fun x y => ?_)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [⟨by simpa, one_mem _⟩, ⟨by simp; linarith, zero_mem _⟩, m ..]
  · rw [map_inv, le_mul_inv_iff₀ (detRoot_pos _)]
    grw [u, ← first R r]; exact le_of_eq (by ring)

theorem height_torus (t : Fin n → ℝ) : (spread t).exp ≤ height (torus E t) ∧ height (torus E t) ≤ (n * spread t).exp := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simpa [height_rank_zero] using Bounded.spread_le le_rfl finZeroElim
  obtain ⟨i, l⟩ := Finite.exists_min t
  have p (j) (_ : j ∈ Finset.univ) := sub_nonneg.2 (l j)
  rw [height, shortest_torus l, detRoot_torus, ← Real.exp_nat_mul, ← Real.exp_sub, show ∑ j, t j - n * t i = ∑ j, (t j - t i) by simp,
    max_eq_right (Real.one_le_exp (Finset.sum_nonneg p)), Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨Bounded.spread_le (Finset.sum_nonneg p) fun j k => (sub_le_sub_left (l k) _).trans (Finset.single_le_sum p (Finset.mem_univ j)),
    (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (Bounded.abs_le_spread t j i)).trans (by simp)⟩

theorem height_siegel (c : IsCompact C) : ∃ B, ∀ t, ∀ c ∈ C,
    Real.exp (Bounded.spread t) ≤ B * height (torus E t * c) ∧ height (torus E t * c) ≤ B * Real.exp (n * Bounded.spread t) := by
  obtain ⟨B, p, a, b⟩ := ((eventually_ge_atTop 0).and ((height_compact c).and (height_compact c.inv))).exists
  refine ⟨B, fun t h m => ⟨(height_torus t).1.trans (a _ h m), ?_⟩⟩
  grw [← (height_torus (E := E) t).2]
  simpa using b (torus E t * h) h⁻¹ (by simpa)

theorem arch_mul_le (a : ∀ i j, ‖arch (g i j)‖ ≤ r) (b : ∀ i j, ‖arch (h i j)‖ ≤ R) (i j) : ‖arch ((g * h) i j)‖ ≤ n * (r * R) :=
  Volume.norm_arch_sum fun k => (congrArg norm (map_mul ..)).trans_le (norm_mul_le_of_le (a i k) (b k j))

theorem arch_compact (c : IsCompact C) : ∀ᶠ R in atTop, ∀ h ∈ C, ∀ i j, ‖arch (h i j)‖ ≤ R := by
  obtain ⟨Z, z, e⟩ := exists_entries c
  obtain ⟨R, b⟩ := z.exists_bound_of_continuousOn (continuous_arch (K := E)).continuousOn
  exact (eventually_ge_atTop R).mono fun _ l h m i j => (b _ (e h m i j)).trans l

theorem exists_reduced_mem {U : Set (GA n E)} (op : IsOpen U) (same : ∀ g ∈ U, ∀ h : GA n E, (∀ p : Place E, comp p h = comp p g) → h ∈ U)
    (meets : ∀ g, ∃ γ, global γ * g ∈ U) : ∃ B, ∀ g : GA n E, ∃ γ, ∃ h ∈ U, g = global γ * scale (-detPos g / (n * Module.finrank ℚ E)) * h ∧
    ∀ i j, ‖arch (h i j)‖ ≤ B * height g ∧ ‖arch (h⁻¹ i j)‖ ≤ B * height g := by
  obtain ⟨C, cpt, red⟩ := reduction n E
  obtain ⟨T, cover⟩ := cpt.elim_finite_subcover (fun γ => (global γ * ·) ⁻¹' U) (fun _ => op.preimage (continuous_const_mul _))
    fun g _ => Set.mem_iUnion.2 (meets g)
  have fin := (T.finite_toSet.image (global (E := E))).isCompact
  obtain ⟨R, ⟨c₁, c₂⟩, t₁, t₂⟩ := (((arch_compact cpt).and (arch_compact cpt.inv)).and ((arch_compact fin).and (arch_compact fin.inv))).exists
  obtain ⟨A, slab⟩ := exists_subset_slab_of_isCompact₂ cpt
  obtain ⟨B, siegel⟩ := height_siegel cpt
  refine ⟨(n * R) ^ 2 * (A.exp * B), fun g => ?_⟩
  obtain ⟨γ, t, -, c, m, e⟩ := red g
  obtain ⟨δ, d, unit⟩ := Set.mem_iUnion₂.1 (cover m)
  let u := t + fun _ => detPos g / (n * Module.finrank ℚ E)
  have small (i) : |u i|.exp ≤ A.exp * (B * height g) := by
    have o : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have d : (1 : ℝ) ≤ Module.finrank ℚ E := Nat.one_le_cast.2 Module.finrank_pos
    have s : |detPos c| ≤ A := slab m
    have : n * |u i| ≤ A + n * spread t := by
      rw [← Nat.abs_cast n, ← abs_mul, show n * u i = detPos c / Module.finrank ℚ E + ∑ j, (t i - t j) by simp [u, e]; field_simp; ring]
      grw [abs_add_le, abs_div, Nat.abs_cast, div_le_self (abs_nonneg _) d, s, Finset.abs_sum_le_sum_abs,
        Finset.sum_le_sum fun j _ => Bounded.abs_le_spread t i j]; simp
    rw [e, mul_assoc, height_global_mul]
    grw [← (siegel t c m).1, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg (detPos c)])
  have key (w : Fin n → ℝ) (l : ∀ i, w i ≤ |u i|) (x y : GA n E) (a : ∀ i j, ‖arch (x i j)‖ ≤ R) (b : ∀ i j, ‖arch (y i j)‖ ≤ R)
      (i j) : ‖arch ((x * torus E w * y) i j)‖ ≤ (n * R) ^ 2 * (A.exp * B) * height g := by
    refine (arch_mul_le (arch_mul_le a fun i j => le_trans ?_ (small i)) b i j).trans_eq (by ring)
    rw [coe_torus, diagonal_apply]
    split_ifs
    exacts [by simpa only [arch_dilate, norm_algebraMap', Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp] using l i, by simp [Real.exp_nonneg]]
  refine ⟨γ * δ⁻¹, global δ * torus E u * c, same _ unit _ fun p => by simp only [map_mul, comp_torus, mul_one], ?_,
    fun i j => ⟨key _ (fun _ => le_abs_self _) _ _ (t₁ _ ⟨δ, d, rfl⟩) (c₁ c m) i j, ?_⟩⟩
  · rw [torus_add, ← scale_eq_torus, neg_div, scale_neg]
    generalize detPos g / (n * Module.finrank ℚ E) = s
    rw [← commute_scale s, ← mul_assoc (global δ), ← commute_scale s, e, map_mul, map_inv]; group
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← torus_neg, ← mul_assoc c⁻¹]
    exact key _ (fun _ => neg_le_abs _) _ _ (c₂ _ (by simpa)) (t₂ _ ⟨δ, d, (inv_inv _).symm⟩) i j

theorem exists_denominator (c : IsCompact C) : ∃ N : ℕ, N ≠ 0 ∧ ∀ h ∈ C, ∀ i j, N * h i j ∈ GaussianFoundations.Ideles.integral E := by
  obtain ⟨Z, z, e⟩ := exists_entries c
  obtain ⟨M, ne, B, p, l⟩ := Bounded.exists_scale z one_ne_zero
  exact ⟨M, ne, fun h m i j => mul_comm (h i j) M ▸ (small_subset_cube (l _ (e h m i j) _ _ (Bounded.natCast_mem_small M))).2⟩

variable (n E) in
theorem exists_reduced : ∃ N : ℕ, N ≠ 0 ∧ ∃ B, ∀ g : GA n E, ∃ γ, ∃ h : GA n E, g = global γ * scale (-detPos g / (n * Module.finrank ℚ E)) * h ∧
    ∀ i j, N * h i j ∈ cube E (B * height g) ∧ N * h⁻¹ i j ∈ cube E (B * height g) := by
  obtain ⟨C, cpt, red⟩ := reduction n E
  obtain ⟨N, ne, whole⟩ := exists_denominator (cpt.union cpt.inv)
  let V := {h : GA n E | ∀ i j, N * h i j ∈ GaussianFoundations.Ideles.integral E}
  have op : IsOpen V := by
    simp only [V, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_integral.preimage ((Units.continuous_val.matrix_elem i j).const_mul _)
  have same (g) (m : g ∈ V) (h : GA n E) (e : ∀ p : Place E, comp p h = comp p g) : h ∈ V := fun i j p => by
    have := m i j p
    rwa [map_mul, ← RamanujanBound.Cusp.comp_apply, ← e, RamanujanBound.Cusp.comp_apply, ← map_mul] at this
  replace same (g) (m : g ∈ V ∩ V⁻¹) (h : GA n E) (e : ∀ p : Place E, comp p h = comp p g) : h ∈ V ∩ V⁻¹ :=
    ⟨same g m.1 h e, same g⁻¹ m.2 h⁻¹ fun p => by simp only [map_inv, e]⟩
  obtain ⟨B, b⟩ := exists_reduced_mem (op.inter op.inv) same fun g => by
    obtain ⟨γ, t, -, c, m, rfl⟩ := red g
    refine ⟨γ⁻¹, same c ⟨whole _ (.inl m), whole _ (.inr (by simpa))⟩ _ fun p => ?_⟩
    rw [map_inv global, mul_assoc, inv_mul_cancel_left, map_mul, comp_torus, one_mul]
  have key {z : Adele E} {r} (l : ‖arch z‖ ≤ B * r) : ‖arch ((N : Adele E) * z)‖ ≤ N * B * r := by
    grw [← nsmul_eq_mul, map_nsmul, norm_nsmul_le, l, mul_assoc]
  refine ⟨N, ne, N * B, fun g => ?_⟩
  obtain ⟨γ, h, m, e, l⟩ := b g
  exact ⟨γ, h, e, fun i j => ⟨⟨key (l i j).1, m.1 i j⟩, key (l i j).2, m.2 i j⟩⟩

variable (n E) in
theorem height_dual : ∃ B, ∀ g : GA n E, height (dual g) ≤ B * height g ^ n := by
  obtain ⟨C, cpt, red⟩ := reduction n E
  obtain ⟨A, a⟩ := height_siegel cpt
  obtain ⟨B, b⟩ := height_siegel (cpt.image continuous_dual)
  refine ⟨|B| * A ^ n, fun g => ?_⟩
  obtain ⟨γ, t, -, c, m, rfl⟩ := red g
  have : spread (-t) ≤ spread t := Bounded.spread_le Bounded.spread_nonneg fun i j =>
    le_trans (by simp; linarith [le_abs_self (t j - t i)]) (Bounded.abs_le_spread t j i)
  simp only [mul_assoc, map_mul, dual_global, height_global_mul, dual_torus, ← mul_pow]
  grw [(b (-t) _ ⟨c, m, rfl⟩).2, ← (a t c m).1, ← Real.exp_nat_mul, ← this, ← le_abs_self B]

end Grand.Cusp
