import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Crossing
import Gln.GaussianModel.AllRanks.TestFunctions.Poisson
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace Grand.Twisted
open Filter Topology 𝔸 Matrix Mirror ComplexConjugate Function MeasureTheory
open Far
open ZMod (toCircle)
noncomputable section
attribute [local instance] Mirror.factPrime

variable {n N N' : ℕ} {p : Nat.Primes} {g : GL (Fin n) 𝔸} {s t l : Fin n → ℚ} {E : Type} [NormedAddCommGroup E] {f f' : (Fin n → 𝔸) → ℝ} {K : Set (Fin n → 𝔸)}
  {ε : ℝ} (c : Crossing n p) (φ : Test (Fin n) ℂ)

def Den (N : ℕ) (t : Fin n → ℚ) : Prop := ∃ z : Fin n → ℤ, (N : ℚ) • t = (z · : _ → ℚ)

theorem den_iff (z : N ≠ 0) (m : finiteGL g ∈ integralGL _) : Den N t ↔ finite (address g t) ∈ lattice _ (N : ℚ)⁻¹ := by
  rw [address_apply, finite_mulVec]
  refine .trans ?_ (integralGL_mem_iff m).symm
  simp [Den, funext_iff, mem_lattice, Classical.skolem, show ∀ i, ratToFinite t i = algebraMap ℚ 𝔸f (t i) from fun _ => rfl, algebraMap_mem_multiples, inv_mul_eq_iff_eq_mul₀, z,
    eq_comm (a := (N : ℚ) * _)]

theorem mem_of_ne_zero {x} (h : φ x ≠ 0) : finite x ∈ lattice _ (φ.level : ℚ)⁻¹ := by_contra fun m => h (by simpa using congr($(φ.hasLevel.slice_eq_zero m) (real x)))

theorem smul_pole (u : (N : ZMod p) ≠ 0) (a : ℤ) : ∃ y ∈ multiples N, (a / N * p : ℚ) • (pole p).1 = algebraMap ℚ 𝔸 (a / N) + (0, y) := by
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_map (f := Nat.castRingHom (ZMod p)) u)
  refine ⟨_, multiples_le (q := N) a (by push_cast; field_simp) (smul_mem_multiples (a / N) (pole_mem_multiples (p := p) (N := N * N)
    (by simpa [← ZMod.natCast_eq_zero_iff]))), ?_⟩
  rw [mul_smul, Algebra.algebraMap_eq_smul_one, Nat.cast_smul_eq_nsmul]
  ext <;> simp [p.2.ne_zero, smul_sub]

theorem psi_pole {q j} (u : (N : ZMod p) ≠ 0) : HasResidue N q (j : ZMod p) → psi (q • (pole p).1) = toCircle j := fun ⟨a, e, e'⟩ => by
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_map (f := Nat.castRingHom (ZMod p)) u)
  obtain ⟨k, d⟩ : ((p : ℕ) : ℤ) ∣ a - N * j.val := by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, e']
  have d : q = j.val + k / N * p := by
    have := congr(($d : ℚ)); simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← e] at this; field_simp; linear_combination this
  obtain ⟨y, m, f⟩ := smul_pole u k
  rw [d, add_smul, f, psi.map_add_eq_mul, psi.map_add_eq_mul, psi_algebraMap, psi_finite_eq_one.2 (mem_Zhat_of_multiples m), mul_one, mul_one,
    Nat.cast_smul_eq_nsmul, psi.map_nsmul_eq_pow, psi_of_mem pole_mem, pole_real, ← AddChar.map_nsmul_eq_pow]
  exact Circle.ext (by simp [ZMod.toCircle_apply, Real.fourierChar_apply, -ZMod.natCast_val]; ring_nf)

theorem psi_address (u : (N : ZMod p) ≠ 0) (u' : (N' : ZMod p) ≠ 0) : Den N l → Den N' t → psi (address c.h l ⬝ᵥ address c.g t) = toCircle (res p c.π l * res p c.α t)
  | ⟨_, a⟩, ⟨_, b⟩ => by
    rw [c.address_dot, smul_sub, ← Algebra.algebraMap_eq_smul_one, psi.map_add_eq_mul, psi.map_sub_eq_div, psi_algebraMap, psi_algebraMap, one_mul, div_one,
      psi_pole (by simp [u, u']) ((hasResidue_of_eq c.π a u).1.mul (hasResidue_of_eq c.α b u').1)]

def orders (f : (Fin n → 𝔸) → E) (j : ZMod p) : E := ∑' t : res p c.α ⁻¹' {j}, f (address c.g t)

theorem sum_orders [CompleteSpace E] {f : (Fin n → 𝔸) → E} (s : Summable (f <| address c.g ·)) : ∑ j, orders c f j = ∑' t, f (address c.g t) :=
  (hasSum_fintype _).unique (s.hasSum.tsum_fiberwise (res p c.α))

theorem orders_nonneg (z : ∀ u, 0 ≤ f u) (j) : 0 ≤ orders c f j := tsum_nonneg fun _ => z _
theorem summable_test (g) : Summable fun t => ‖φ (address g t)‖ := by simpa [address_apply] using φ.summable_affine g 0

theorem summable_of_compact (k : IsCompact K) (s : support f ⊆ K) (g) : Summable (f <| address g ·) :=
  summable_of_hasFiniteSupport ((finite_address g k).subset fun _ h => s h)

theorem orders_eq_sum {S : Finset _} (h : ∀ t, f (address c.g t) ≠ 0 → t ∈ S) (j) : orders c f j = ∑ t ∈ S with res p c.α t = j, f (address c.g t) := by
  rw [orders, tsum_subtype _ (f <| address c.g ·), tsum_eq_sum (s := S) fun t n => by simp [not_imp_comm.1 (h t) n], Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ => by split <;> simp [*]

theorem orders_res (i : Set.InjOn (res p c.α) (address c.g ⁻¹' K)) (s : support f ⊆ K) (m : address c.g t ∈ K) : orders c f (res p c.α t) = f (address c.g t) :=
  tsum_eq_single (⟨t, rfl⟩ : res p c.α ⁻¹' {res p c.α t}) fun u n => by_contra fun h => n (Subtype.ext (i (s h) m u.2))

theorem exists_of_orders {j} (h : orders c f j ≠ 0) : ∃ t, f (address c.g t) ≠ 0 ∧ res p c.α t = j := by
  contrapose! h
  exact (tsum_congr fun t : res p c.α ⁻¹' {j} => not_not.1 (mt (h t.1) (not_not.2 t.2))).trans tsum_zero

theorem orders_le {j} (i : Set.InjOn (res p c.α) (address c.g ⁻¹' K)) (s : support f ⊆ K) (z : 0 ≤ ε)
    (h : ∀ t, address c.g t ∈ K → res p c.α t = j → f (address c.g t) ≤ ε) : orders c f j ≤ ε := by
  obtain e | e := eq_or_ne (orders c f j) 0
  · rwa [e]
  obtain ⟨t, m, rfl⟩ := exists_of_orders c e
  exact (orders_res c i s (s m)).trans_le (h t (s m) rfl)

theorem orders_swap (u : (φ.level : ZMod p) ≠ 0) (a : ZMod p) : orders c.swap φ a = ∑' z, φ (address (dualGL c.g) z + address c.h ((a.val : ℚ) • (c.α · : _ → ℚ))) := by
  set l : Fin n → ℚ := (a.val : ℚ) • (c.α · : _ → ℚ)
  have n0 := ne_zero_of_map (f := Nat.castRingHom (ZMod p)) u
  have : (φ.level : ℚ) ≠ 0 := mod_cast n0
  have d := c.swap.dot
  have d' := (cast_dot (R := ℚ) c.π c.α).trans congr(($d : ℚ))
  have el : (φ.level : ℚ) • l = ((((φ.level * a.val : ℤ) • c.α) ·) : _ → ℚ) := by ext; simp [l, mul_assoc, -ZMod.natCast_val]
  have ml := (den_iff n0 c.integral_h).1 ⟨_, el⟩
  have key {s z} (e : (φ.level : ℚ) • s = ((z : Fin n → ℤ) · : _ → ℚ)) : res p c.π (s + l) = a ↔ ((c.π ⬝ᵥ z : ℤ) : ZMod p) = 0 := by
    rw [← mul_right_inj' u, (hasResidue_of_eq c.π (z := z + (φ.level * a.val : ℤ) • c.α) (by rw [smul_add, e, el]; ext; simp [-ZMod.natCast_val]) u).2, dotProduct_add, dotProduct_smul,
      show c.π ⬝ᵥ c.α = 1 from d]
    simp
  let e := Units.map (dilation (R := ℚ) d) (.mk0 ((p : ℕ) : ℚ) (mod_cast p.2.ne_zero))
  rw [orders, tsum_subtype _ (φ <| address c.swap.g ·), ← ((MulAction.toPerm e).trans (.addRight l)).tsum_eq]
  refine tsum_congr fun z => ?_
  have st : dilation d ((p : ℕ) : ℚ) *ᵥ z = z + (((p : ℕ) - 1) * ((c.π · : _ → ℚ) ⬝ᵥ z)) • (c.α · : _ → ℚ) := dilation_mulVec ..
  have sd : (c.π · : _ → ℚ) ⬝ᵥ dilation d ((p : ℕ) : ℚ) *ᵥ z = ((c.π · : _ → ℚ) ⬝ᵥ z) * (p : ℕ) := by rw [st, dotProduct_add, dotProduct_smul, d']; simp; ring
  have ind t : (res p c.π ⁻¹' {a}).indicator (φ <| address c.h ·) t = if res p c.π t = a then φ (address c.h t) else 0 := by split_ifs with h <;> simp [h]
  refine (ind (dilation d ((p : ℕ) : ℚ) *ᵥ z + l)).trans ?_
  generalize dilation d ((p : ℕ) : ℚ) *ᵥ z = s at st sd
  have dt {s z} (e : (φ.level : ℚ) • s = ((z : Fin n → ℤ) · : _ → ℚ)) : (c.π · : _ → ℚ) ⬝ᵥ s = (c.π ⬝ᵥ z : ℤ) / φ.level := by
    rw [← cast_dot, ← e, dotProduct_smul]; simp [this]
  obtain ⟨y, h⟩ | h := em (Den φ.level z)
  · obtain ⟨x, m, f⟩ := smul_pole u (c.π ⬝ᵥ y)
    have : address c.h s = address (dualGL c.g) z + ((0, x) : 𝔸) • address (dualGL c.g) (c.α ·) := (c.swap.address_eq s).trans <| by
      rw [address_apply, address_apply, ← mulVec_smul, ← mulVec_add, show c.swap.α = c.π from rfl, sd, dt h, ← smul_assoc, smul_sub, f, st, dt h]
      exact congrArg _ (funext fun i => by simp [Algebra.smul_def, -Prod.algebraMap_apply]; ring)
    rw [ite_eq_left ((key (z := y + (((p : ℕ) - 1) * (c.π ⬝ᵥ y)) • c.α) (by
      rw [st, smul_add, h, dt h]; ext; simp; field_simp)).2 (by rw [dotProduct_add, dotProduct_smul, show c.π ⬝ᵥ c.α = 1 from d]; simp)), map_add, this, add_right_comm]
    generalize address (dualGL c.g) z + _ = w
    rw [← vec_real_finite (w + _)]
    simp only [map_add, real_smul, finite_smul]
    simpa using congr($(φ.hasLevel.slice_eq (y := finite w + x • finite (address (dualGL c.g) (c.α ·))) (z := finite w)
      (mem_lattice.2 fun i => by
        simpa using mul_mem_multiples m (mem_lattice.1 ((den_iff one_ne_zero (integral_dual c.integral_g)).1 ⟨c.α, one_smul ..⟩) i))) (real w))
  rw [(not_imp_comm (a := φ (address (dualGL c.g) z + address c.h l) = 0)).1
    (fun k => (den_iff n0 (integral_dual c.integral_g)).2 (by simpa using sub_mem (mem_of_ne_zero φ k) ml)) h,
    ite_eq_right_iff]
  refine fun r => by_contra fun k => h ?_
  obtain ⟨y, f⟩ := (den_iff (t := s) n0 c.integral_h).2 (by simpa using sub_mem (mem_of_ne_zero φ k) ml)
  obtain ⟨b, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ((key f).1 r)
  have : (c.π · : _ → ℚ) ⬝ᵥ z = b / φ.level := mul_right_cancel₀ (b := ((p : ℕ) : ℚ)) (mod_cast p.2.ne_zero) (by rw [← sd, dt f, e]; push_cast; ring)
  exact ⟨y - (((p : ℕ) - 1) * b) • c.α, by rw [← sub_eq_of_eq_add st, smul_sub, f, this]; ext; simp; field_simp⟩

theorem poisson (u : (φ.level : ZMod p) ≠ 0) (a : ZMod p) : ∑ j, orders c φ j * conj (toCircle (a * j) : ℂ) = density c.g * orders c.swap φ.transform a := by
  have u' : (φ.transform.level : ZMod p) ≠ 0 := ne_zero_of_dvd_ne_zero u (Nat.cast_dvd_cast φ.level_transform_dvd)
  have e : ((1 : ℕ) : ℚ) • (a.val : ℚ) • (c.α · : _ → ℚ) = ((((a.val : ℤ) • c.α) ·) : _ → ℚ) := by ext; simp [-ZMod.natCast_val]
  have r := (hasResidue_of_eq (p := p) c.π e (by simp)).2
  rw [dotProduct_smul, dotProduct_comm, c.dot, Nat.cast_one, one_mul] at r
  rw [orders_swap c _ u']
  simp only [address_apply (g := dualGL c.g), Test.poisson_affine, dualGL_dualGL, absDet_dualGL, Test.transform_transform]
  rw [← density, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ (mod_cast (density_pos _).ne'), ← (Equiv.neg _).tsum_eq]
  refine ((hasSum_fintype _).unique ?_).trans (tsum_congr (f := fun t => φ (address c.g t) * conj (toCircle (a * res p c.α t) : ℂ)) fun t => ?_)
  · convert (Summable.of_norm (by simpa using summable_test φ c.g)).hasSum.tsum_fiberwise (f := fun t => φ (address c.g t) * conj (toCircle (a * res p c.α t) : ℂ))
      (res p c.α) using 2 with j
    exact tsum_mul_right.symm.trans (tsum_congr fun t => by rw [show res p c.α t = j from t.2])
  simp only [← address_apply]
  simp only [Equiv.neg_apply, map_neg, neg_neg, dotProduct_neg, ← conj_psi]
  obtain z | z := eq_or_ne (φ (address c.g t)) 0
  · simp [z]
  rw [psi_address c (by simp) u ⟨_, e⟩ ((den_iff (ne_zero_of_map (f := Nat.castRingHom (ZMod p)) u) c.integral_g).2 (mem_of_ne_zero φ z)), r]
  simp [mul_comm]

theorem orders_re (w j) : orders c (fun x => (φ x * w).re) j = (orders c φ j * w).re := by
  rw [orders, orders, ← tsum_mul_right, Complex.re_tsum]; exact ((summable_test φ _).of_norm.subtype _).mul_right _

theorem sum_line (u : (φ.level : ZMod p) ≠ 0) (v : (N : ZMod p) ≠ 0) (d : Den N t) (a : ZMod p) (z : Circle) :
    ∑ j, orders c (fun x => (φ x * conj ((z * toCircle (a * (j - res p c.α t)) : Circle) : ℂ)).re) j =
      density c.g * orders c.swap (fun ξ => (φ.transform ξ * psi (ξ ⬝ᵥ address c.g t) * conj (z : ℂ)).re) a := by
  have u' : (φ.transform.level : ZMod p) ≠ 0 := ne_zero_of_dvd_ne_zero u (Nat.cast_dvd_cast φ.level_transform_dvd)
  trans density c.g * orders c.swap (fun ξ => (φ.transform ξ * (toCircle (a * res p c.α t) * conj (z : ℂ))).re) a
  · simp only [orders_re, ← Complex.re_sum, ← Complex.re_ofReal_mul, ← mul_assoc (density c.g : ℂ), ← poisson c φ u, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [mul_sub, AddChar.map_sub_eq_div, div_eq_mul_inv]; simp only [Circle.coe_mul, Circle.coe_inv_eq_conj]; simp; ring)
  refine congrArg _ (tsum_congr fun l => ?_)
  obtain e | e := eq_or_ne (φ.transform (address c.h l)) 0
  · simp [e]
  simp only [Crossing.swap_g, mul_assoc, show res p c.π l = a from l.2,
    psi_address c u' v ((den_iff (ne_zero_of_map (f := Nat.castRingHom (ZMod p)) u') c.integral_h).2 (mem_of_ne_zero _ e)) d]

theorem exists_tile_le : ∃ b : (Fin n → ℚ) → ℝ, Summable b ∧ ∀ q, ∀ x ∈ tile (Fin n), ‖φ (rat q + x)‖ ≤ b q := by
  obtain ⟨B, cB, lB⟩ := exists_compact_tile n
  obtain ⟨R, r⟩ := cB.bddAbove_image (f := fun x => φ.level ^ (Fintype.card (Fin n) * 4) * ((1 + ‖real (-x)‖) ^ (Fintype.card (Fin n) * 4) *
    φ.seminorm (Fintype.card (Fin n) * 4))) (Continuous.continuousOn (by fun_prop))
  refine ⟨_, (Test.summable_ratHeight (Fin n)).mul_right R, fun q x m => ?_⟩
  rw [← sub_neg_eq_add, ← Test.translate_apply]
  refine (Test.norm_rat_le _ q).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (r ⟨x, lB m, rfl⟩)) (by positivity))
  refine mul_le_mul (pow_le_pow_left₀ (by simp) (Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos φ.level) (Test.level_translate_dvd dvd_rfl (neg_mem ?_)))) _)
    (Test.seminorm_translate_le ..) (Test.seminorm_nonneg ..) (by positivity)
  exact mem_lattice.2 fun i => (mem_multiples_inv (NeZero.ne _)).2 (mul_mem (natCast_mem ..) (m i trivial).2)

theorem eventually_tsum_le (h : ∫ x, ‖φ x‖ < ε) : ∀ᶠ g in recedingFilter n, ∑' t, ‖φ (address g t)‖ ≤ ε * density g := by
  obtain ⟨B, cB, lB⟩ := exists_compact_tile n
  obtain ⟨C, pC, card⟩ := Far.exists_card_le cB
  obtain ⟨b, s, le⟩ := exists_tile_le φ
  have z q : 0 ≤ b q := (norm_nonneg _).trans (le q _ (existsUnique_mem_tile 0).choose_spec.1)
  obtain ⟨a, lo, hi⟩ := exists_between h
  obtain ⟨F, tail⟩ := s.vanishing (gt_mem_nhds (div_pos (sub_pos.2 hi) pC))
  obtain ⟨χ, one, mem⟩ := exists_cutoff ((F.finite_toSet.image rat).isCompact.add cB)
  let ψ : ContinuousProfile n := ⟨⟨fun x => χ x * ‖φ x‖, by fun_prop⟩, χ.hasCompactSupport.mul_right⟩
  filter_upwards [card, (tendsto_degree ψ).eventually_le_const (lo.trans_le' (integral_mono_of_nonneg (.of_forall (by simp)) φ.integrable.norm
    (.of_forall fun x => max_le (mul_le_of_le_one_left (norm_nonneg _) (mem x).2) (norm_nonneg _))))] with g card deg
  refine (summable_test φ g).tsum_le_of_sum_le fun S => ?_
  have r := density_pos g
  choose q m using fun t => neg_surjective.exists.1 (existsUnique_mem_tile (address g t)).exists
  rw [← S.sum_filter_add_sum_filter_not (q · ∈ F), show ε * density g = a * density g + C * density g * ((ε - a) / C) by field_simp; ring]
  refine add_le_add ?_ ?_
  · grw [← deg, degree_eq (S := S.filter (q · ∈ F) ∪ vectors g ψ) (by simp +contextual), div_mul_cancel₀ _ r.ne', ← Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by simp)]
    exact Finset.sum_le_sum fun t h => by simp [ψ, one (address g t) ⟨_, ⟨_, (Finset.mem_filter.1 h).2, rfl⟩, _, lB (m t), by simp⟩]
  have : ∑ y ∈ (S.filter (q · ∉ F)).image q, b y < _ := tail _ (Finset.disjoint_left.2 (by simp; clear * -; grind))
  grw [← this.le, Finset.mul_sum,
    Finset.sum_le_sum (g := (b <| q ·)) fun t _ => by simpa using le (q t) _ (m t), Finset.sum_comp]
  refine Finset.sum_le_sum fun y _ => (nsmul_eq_mul ..).trans_le (mul_le_mul_of_nonneg_right (card (rat (-y)) _ fun t h => lB ?_) (z y))
  rw [← (Finset.mem_filter.1 h).2, add_comm]; exact m t

end
end Grand.Twisted
