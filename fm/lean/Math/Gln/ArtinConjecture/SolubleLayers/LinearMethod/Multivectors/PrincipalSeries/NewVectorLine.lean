import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.SphericalFunctions
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology Matrix
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {R : Type} [CommRing R] [Algebra ℂ_[p] R]
  {ϰ : Kˣ →* ℂ_[p]ˣ} {i : Fin N} {x y : K} {g k : GL (Fin N) K} {η : Fin N → Kˣ →* Rˣ}

theorem mul_int (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := (norm_mul_le_of_le a b).trans (one_mul _).le

theorem single_int (a : ‖x‖ ≤ 1) (i j) : ‖(Pi.single i x : Fin N → K) j‖ ≤ 1 := by rw [Pi.single_apply]; split_ifs; exacts [a, by simp]

theorem sub_int (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by rw [← norm_one (α := K)] at *; exact (ball (1 : K)).sub_mem a b

open scoped Matrix.Norms.Elementwise in
theorem exists_rank_one (a b : Fin N → K) (ha : ∀ j, ‖a j‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (u : ‖1 + b ⬝ᵥ a‖ = 1) (t : ∀ i, ∀ j < i, a i * b j = 0) :
    ∃ g : UpperBorel K N, g.1 ∈ K0 K N ∧ g.1.1 = 1 + vecMulVec a b := by
  have int : ∀ b : Fin N → K, (∀ j, ‖b j‖ ≤ 1) → ‖1 + vecMulVec a b‖ ≤ 1 := fun b hb =>
    add_le one_le ((norm_le_iff zero_le_one).2 fun i j => mul_int (ha i) (hb j))
  have ne : 1 + b ⬝ᵥ a ≠ 0 := norm_ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have e : (1 + vecMulVec a b) * (1 + vecMulVec a (-(1 + b ⬝ᵥ a)⁻¹ • b)) = 1 := by
    rw [add_mul, mul_add, mul_add, vecMulVec_mul_vecMulVec]; refine Matrix.ext fun i j => ?_; simp [vecMulVec_apply]; field_simp; ring
  exact ⟨⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, fun i j (l : j < i) => by simp only [Matrix.add_apply, one_apply_ne l.ne', vecMulVec_apply, t i j l, add_zero]⟩,
    ⟨int b hb, int _ fun j => mul_int (by rw [norm_neg, norm_inv, u, inv_one]) (hb j)⟩, rfl⟩

attribute [local irreducible] K0

variable (ϰ) in
def cond : AddSubgroup K := .ofSub {x | ∀ u : Kˣ, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ ‖x‖ → ϰ u = 1}
  ⟨0, fun u _ h => by rw [norm_zero, norm_le_zero_iff, sub_eq_zero, Units.val_eq_one] at h; rw [h, ϰ.map_one]⟩
  fun x a y b u n h => (le_max_iff.1 (h.trans (IsUltrametricDist.norm_add_le_max _ _))).elim (a u n) (norm_neg y ▸ b u n)

theorem cond_mono (m : x ∈ cond ϰ) (le : ‖y‖ ≤ ‖x‖) : y ∈ cond ϰ := fun u n h => m u n (h.trans le)

theorem cond_mul (m : x ∈ cond ϰ) (le : ‖y‖ ≤ 1) : x * y ∈ cond ϰ := cond_mono m ((norm_mul_le_of_le le_rfl le).trans (mul_one _).le)

theorem cond_nhds (h : IsLocallyConstant ϰ) : ∀ᶠ x in 𝓝 0, x ∈ cond ϰ := by
  obtain ⟨r, r0, h⟩ := (Units.isEmbedding_val₀.isInducing.basis_nhds (x := (1 : Kˣ)) Metric.nhds_basis_ball).eventually_iff.1 (h.eventually_eq 1)
  exact (tendsto_norm_zero.eventually_lt_const r0).mono fun x l u _ le => (h (mem_ball_iff_norm.2 (le.trans_lt l))).trans ϰ.map_one

theorem row_mul (h : ∀ j ≠ i, k.1 i j ∈ cond ϰ) (m : g ∈ K0 K N) (l) : (k * g).1 i l - k.1 i i * g.1 i l ∈ cond ϰ := by
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_add_sum_compl i, add_sub_cancel_left]
  exact sum_mem fun j n => cond_mul (h j (by simpa using n)) (K0_int m _ _)

variable (ram : ¬∀ u : Kˣ, ‖u.1‖ = 1 → ϰ u = 1) (lc : IsLocallyConstant ϰ)

include ram in
theorem row_unit (m : k ∈ K0 K N) (h : ∀ j ≠ i, k.1 i j ∈ cond ϰ) : ‖k.1 i i‖ = 1 := by
  have r := row_mul h (inv_mem m) i
  rw [mul_inv_cancel, Units.val_one, one_apply_eq] at r
  have := IsUltrametricDist.norm_add_le_max (1 - k.1 i i * k⁻¹.1 i i) (k.1 i i * k⁻¹.1 i i)
  rw [sub_add_cancel, norm_one, le_max_iff] at this
  exact (K0_int m i i).antisymm ((this.resolve_left fun l => ram fun u n => r u n ((sub_int n.le norm_one.le).trans l)).trans
    ((norm_mul_le_of_le le_rfl (K0_int (inv_mem m) i i)).trans (mul_one _).le))

variable (i)

def newGrp : Subgroup (GL (Fin N) K) where
  carrier := {k | k ∈ K0 K N ∧ ∀ j ≠ i, k.1 i j ∈ cond ϰ}
  one_mem' := ⟨one_mem _, fun j n => by simp [n.symm]⟩
  mul_mem' {k g} a b := ⟨mul_mem a.1 b.1, fun j n => by
    simpa only [mul_comm (g.1 i j), sub_add_cancel] using add_mem (row_mul a.2 b.1 j) (cond_mul (b.2 j n) (K0_int a.1 i i))⟩
  inv_mem' a := ⟨inv_mem a.1, fun j n => cond_mono (row_mul a.2 (inv_mem a.1) j) (by
    rw [mul_inv_cancel, Units.val_one, one_apply_ne n.symm, zero_sub, norm_neg, norm_mul, row_unit ram a.1 a.2, one_mul])⟩

def newChar : newGrp i ram →* ℂ_[p]ˣ :=
  have n (k : newGrp i ram) := row_unit ram k.2.1 k.2.2
  .mk' (fun k => ϰ (.mk0 _ (norm_ne_zero_iff.1 ((n k).trans_ne one_ne_zero)))) fun a b => by
    rw [← ϰ.map_mul, ← div_eq_one, ← ϰ.map_div]
    refine row_mul a.2.2 b.2.1 i _ ?_ ?_
    · simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0, norm_div, norm_mul, n, mul_one, div_one]
    · rw [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _)]
      simp only [Units.val_mul, Units.val_mk0, norm_div, norm_mul, n, mul_one, div_one]; rfl

theorem newChar_one (m : k ∈ K0 K N) (h : ∀ j, (k.1 - 1) i j ∈ cond ϰ) : ∃ m, newChar i ram ⟨k, m⟩ = 1 :=
  have r : ∀ j ≠ i, k.1 i j ∈ cond ϰ := fun j n => by simpa [n.symm] using h j
  ⟨⟨m, r⟩, h i (.mk0 _ _) (row_unit ram m r) (by simp)⟩

include lc in
theorem newChar_nhds : ∀ᶠ k in 𝓝 1, ∃ m, newChar i ram ⟨k, m⟩ = 1 := by
  filter_upwards [isOpen_K0.mem_nhds (K0 K N).one_mem, eventually_all.2 fun j =>
    (((Units.continuous_val.sub (continuous_const (y := 1))).matrix_elem i j).tendsto' (1 : GL (Fin N) K) 0 (by simp)).eventually (cond_nhds lc)]
    with k using newChar_one i ram

theorem scalar_K0 (u : Kˣ) (h : ‖u.1‖ = 1) : GeneralLinearGroup.scalar (Fin N) u ∈ K0 K N := by
  have : ∀ u : Kˣ, ‖u.1‖ = 1 → ∀ i j, ‖(GeneralLinearGroup.scalar (Fin N) u).1 i j‖ ≤ 1 := fun u h i j => by
    show ‖if i = j then u.1 else 0‖ ≤ 1
    split_ifs; exacts [h.le, by simp]
  exact mem_K0 (this u h) (this u⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]))

def newLine : Line K N where
  J := newGrp i ram
  isOpen := Subgroup.isOpen_of_mem_nhds _ ((newChar_nhds i ram lc).mono fun _ h => h.1)
  int _ m := K0_int m.1
  cen u h := ⟨scalar_K0 u h, fun j n => (congrArg (· ∈ cond ϰ) (diagonal_apply_ne (fun _ => u.1) n.symm)).mpr (zero_mem _)⟩
  ϰ := newChar i ram
  smooth := locConst_of_one (((continuous_subtype_val.tendsto (1 : newGrp i ram)).eventually (newChar_nhds i ram lc)).mono fun _ h => h.2)

variable (ϰ) in
def Passes (w : Fin N → K) : Prop :=
  ∀ u : Kˣ, ‖u.1‖ = 1 → ∀ a : Fin N → K, (∀ j, ‖a j‖ ≤ 1) → a i = u - 1 → (∀ j > i, a j = 0) → w ⬝ᵥ a ∈ cond ϰ → ϰ u = 1

variable {i}

theorem Passes.low {w} (T : Passes ϰ i w) (int : ∀ j, ‖w j‖ ≤ 1) (j) (l : j < i) : w j ∈ cond ϰ := by
  intro u n le
  obtain ⟨t, ht, e⟩ : ∃ t : K, ‖t‖ ≤ 1 ∧ w j * t = u.1 - 1 :=
    ⟨(u.1 - 1) / w j, by rw [norm_div]; exact div_le_one_of_le₀ le (norm_nonneg _),
      mul_div_cancel_of_imp' fun z => by rwa [z, norm_zero, norm_le_zero_iff] at le⟩
  refine T u n (Pi.single i (w j * t) - Pi.single j (t * w i)) (fun a => ?_) ?_ (fun a h => ?_) ?_
  · rw [Pi.sub_apply]; exact sub_int (single_int (mul_int (int j) ht) i a) (single_int (mul_int ht (int i)) j a)
  · simp [l.ne', e]
  · simp [h.ne', (l.trans h).ne']
  rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_rotate', sub_self]; exact zero_mem _

include ram lc in
theorem Passes.unit {w} (T : Passes ϰ i w) (int : ∀ j, ‖w j‖ ≤ 1) : 1 ≤ ‖w i‖ := not_lt.1 fun lt => by
  obtain ⟨e, h⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).eventually (cond_nhds lc)).exists
  induction e with
  | zero => exact ram fun u n => h u n ((sub_int n.le norm_one.le).trans (by simp))
  | succ e ih =>
    exact ih fun u n le => T u n (Pi.single i (u - 1)) (single_int (sub_int n.le norm_one.le) _) (by simp) (fun a h => by simp [h.ne'])
      (cond_mono h (by rw [dotProduct_single, pow_succ', norm_mul, norm_mul]; gcongr))

variable (hη : ∀ k (u : Kˣ), ‖(u : K)‖ = 1 → (η k u : R) = if k = i then algebraMap ℂ_[p] R (ϰ u) else 1)
include hη

theorem new_test {f} (E : (newLine i ram lc).Eigen η f) (m : k ∈ K0 K N) (ne : f k ≠ 0) {u : Kˣ} (n : ‖u.1‖ = 1) (a : Fin N → K)
    (int : ∀ j, ‖a j‖ ≤ 1) (ai : a i = u - 1) (z : ∀ j > i, a j = 0) (h : k⁻¹.1 i ⬝ᵥ a ∈ cond ϰ) : ϰ u = 1 := by
  obtain ⟨b, hb, e⟩ := exists_rank_one a (Pi.single i 1) int (single_int norm_one.le i) (by rwa [single_one_dotProduct, ai, add_sub_cancel])
    fun j l lt => by obtain rfl | n := eq_or_ne l i; exacts [by simp [z j lt], by simp [n]]
  obtain ⟨j, one⟩ := newChar_one i ram (k := k⁻¹ * b.1 * k⁻¹⁻¹) (mul_mem (mul_mem (inv_mem m) hb) (inv_mem (inv_mem m))) fun j => by
    rw [conj_sub, e, add_sub_cancel_left, mul_vecMulVec, vecMulVec_mul, single_one_vecMul, inv_inv]; exact cond_mul h (K0_int m i j)
  have : f (k * (k⁻¹ * b.1 * k⁻¹⁻¹)) = (newChar i ram ⟨_, j⟩ : ℂ_[p]) • f k := E.right k ⟨_, j⟩
  have d : dg i b = u := Units.ext ((congrFun₂ e i i).trans (by simp [vecMulVec_apply, ai]))
  rw [one, mul_assoc, mul_inv_cancel_left, ((inPrincipalSeries_iff η).1 E.1).2] at this
  exact Units.ext (smul_left_injective ℂ_[p] ne (by
    simpa [chi_apply, modulus_eq_one_of_norm_eq_one (norm_diagonal_eq_one_of_mem_K0 hb _), hη _ _ (norm_diagonal_eq_one_of_mem_K0 hb _), d, Algebra.smul_def] using this))

theorem new_supp (f) (E : (newLine i ram lc).Eigen η f) (k) (m : k ∈ K0 K N) (ne : f k ≠ 0) : k ∈ cell (newGrp i ram) := by
  obtain ⟨w, ew, int, T⟩ : ∃ w, k⁻¹.1 = w ∧ (∀ j, ‖w i j‖ ≤ 1) ∧ Passes ϰ i (w i) :=
    ⟨k⁻¹.1, rfl, K0_int (g := k⁻¹) ((K0 K N).inv_mem m) i, fun u => new_test ram lc hη E m ne (u := u)⟩
  have low := T.low int
  have un := T.unit ram lc int
  obtain ⟨b, hb, e⟩ := exists_rank_one (Pi.single i (w i i)⁻¹) (fun j => if i < j then -w i j else 0)
    (single_int ((norm_inv _).trans_le (inv_le_one_of_one_le₀ un)) _) (fun j => by split_ifs; exacts [(norm_neg _).trans_le (int j), by simp]) (by simp)
    fun a j l => by obtain rfl | n := eq_or_ne a i; exacts [by simp [l.not_gt], by simp [n]]
  refine ⟨b, (k⁻¹ * b.1)⁻¹, (newGrp i ram).inv_mem (x := k⁻¹ * b.1) ⟨(K0 K N).mul_mem ((K0 K N).inv_mem m) hb, fun j n => ?_⟩, by simp⟩
  rw [Units.val_mul, ew, e, mul_add, mul_vecMulVec]
  obtain l | l := n.lt_or_gt
  · simpa [vecMulVec_apply, l.not_gt] using low j l
  · rw [Matrix.add_apply, vecMulVec_apply, mulVec, dotProduct_single, mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_le un))]; simp [l]

end ArtinSoluble.L.Multivectors.PS
