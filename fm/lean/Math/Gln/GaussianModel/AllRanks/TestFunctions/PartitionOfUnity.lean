import Gln.GaussianModel.AllRanks.TestFunctions.Poisson

noncomputable section

namespace Grand.Test.WaveIndex

open MeasureTheory Filter Topology 𝔸
open scoped SchwartzMap ContDiff

variable {ι : Type} [Fintype ι]

open Real in
def squarePartitionBump (x : ℝ) : ℝ := sin (π / 2 * smoothTransition (2 * x + 1)) * cos (π / 2 * smoothTransition (2 * x))

@[fun_prop] theorem contDiff_squarePartitionBump : ContDiff ℝ ∞ squarePartitionBump :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sin.mul (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).cos

theorem abs_lt_of_squarePartitionBump {x : ℝ} (h : squarePartitionBump x ≠ 0) : |x| < 2⁻¹ := by
  refine abs_lt.2 ⟨?_, ?_⟩ <;> contrapose! h
  · simp [squarePartitionBump, Real.smoothTransition.zero_of_nonpos (x := 2 * x + 1) (by linarith)]
  · simp [squarePartitionBump, Real.smoothTransition.one_of_one_le (x := 2 * x) (by linarith)]

theorem squarePartitionBump_sq {x : ℝ} (a : 0 ≤ x) (b : x ≤ 2⁻¹) : squarePartitionBump x ^ 2 + squarePartitionBump (x - 2⁻¹) ^ 2 = 1 := by
  simp [squarePartitionBump, mul_sub, Real.smoothTransition.zero_of_nonpos (x := 2 * x - 1) (by linarith), Real.smoothTransition.one_of_one_le (x := 2 * x + 1) (by linarith)]

def windowReal : 𝓢(Euc ι, ℝ) := HasCompactSupport.toSchwartzMap (f := fun u : Euc ι => ∏ i, squarePartitionBump (u i))
  (.intro (isCompact_closedBall 0 (∑ _ : ι, 2⁻¹)) fun u h => by_contra fun n => h <| mem_closedBall_zero_iff.2 <|
    (norm_le_sum_abs u).trans (Finset.sum_le_sum fun i m => (abs_lt_of_squarePartitionBump (Finset.prod_ne_zero_iff.1 n i m)).le))
  (contDiff_prod fun i _ => contDiff_squarePartitionBump.comp (EuclideanSpace.proj i : Euc ι →L[ℝ] ℝ).contDiff)

def window : Test ι ℝ := cell windowReal 0 1

def centre (a : ι → ℚ) : ι → 𝔸 := fun i => ((a i : ℝ) / 2, algebraMap ℚ 𝔸f (a i))

open Classical in
def factor (x : 𝔸) : ℝ := if x.2 ∈ Zhat then squarePartitionBump x.1 else 0

theorem window_apply (x : ι → 𝔸) : window x = ∏ i, factor (x i) := by
  classical
  simp only [factor, Fintype.prod_ite_zero]
  exact (cell_apply _ _ one_ne_zero x).trans (if_congr (by simp [mem_lattice_one]) rfl rfl)

theorem of_window {x : ι → 𝔸} (h : window x ≠ 0) (i) : (x i).2 ∈ Zhat ∧ |(x i).1| < 2⁻¹ := by
  classical
  rw [window_apply, Finset.prod_ne_zero_iff] at h
  exact (ite_ne_right_iff.1 (h i (by simp))).imp_right abs_lt_of_squarePartitionBump

theorem hasSum_window (x : ι → 𝔸) : HasSum (fun a => window (x - centre a) ^ 2) 1 := by
  classical
  have (x : 𝔸) : ∃ S : Finset ℚ, (∀ a ∉ S, factor (x - ((a : ℝ) / 2, algebraMap ℚ 𝔸f a)) = 0) ∧ ∑ a ∈ S, factor (x - ((a : ℝ) / 2, algebraMap ℚ 𝔸f a)) ^ 2 = 1 := by
    obtain ⟨q, m, a, b⟩ : ∃ q : ℚ, x.2 - algebraMap ℚ 𝔸f q ∈ Zhat ∧ 0 ≤ x.1 - q / 2 ∧ x.1 - q / 2 ≤ 2⁻¹ := by
      obtain ⟨q, m⟩ := exists_sub_mem_Zhat x.2
      refine ⟨q + ⌊2 * x.1 - q⌋, by simpa [sub_sub] using sub_mem m (intCast_mem Zhat ⌊2 * x.1 - q⌋), ?_⟩
      push_cast; constructor <;> linarith [Int.floor_le (2 * x.1 - q), Int.lt_floor_add_one (2 * x.1 - q)]
    refine ⟨{q, q + 1}, fun r n => by_contra fun h => n ?_, ?_⟩
    · obtain ⟨c, d⟩ := ite_ne_right_iff.1 h
      obtain ⟨k, e⟩ := (algebraMap_mem_Zhat (q := r - q)).1 (by simpa using sub_mem m c)
      obtain rfl : r = q + k := by linarith
      obtain ⟨d, e⟩ := abs_lt.1 (abs_lt_of_squarePartitionBump d)
      simp only [Prod.fst_sub, Rat.cast_add, Rat.cast_intCast] at d e
      have : -1 < k ∧ k < 2 := by rify; constructor <;> linarith
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals simp
    · rw [Finset.sum_pair (by simp), ← squarePartitionBump_sq a b]
      simp [factor, ← sub_sub, m, sub_mem m (one_mem Zhat), add_div]
  choose S z s using this
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (f := fun a => window (x - centre a) ^ 2) (s := Fintype.piFinset fun i => S (x i)) fun a n => ?_
  · simp only [window_apply, ← Finset.prod_pow]
    exact (Finset.prod_eq_one fun i _ => s (x i)).symm.trans (Finset.prod_univ_sum ..)
  · obtain ⟨i, n⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 n)
    rw [window_apply, sq_eq_zero_iff]; exact Finset.prod_eq_zero (Finset.mem_univ i) (z _ _ n)

theorem eq_zero_of_window {x : ι → 𝔸} {t} (a : window x ≠ 0) (b : window (rat t + x) ≠ 0) : t = 0 := funext fun i => by
  obtain ⟨a, c⟩ := of_window a i
  obtain ⟨b, d⟩ := of_window b i
  obtain ⟨k, e⟩ := (algebraMap_mem_Zhat (q := t i)).1 (by simpa using sub_mem b a)
  simp [abs_lt, ← e] at c d ⊢
  have : -1 < k ∧ k < 1 := by rify; constructor <;> linarith [c.1, c.2, d.1, d.2]
  omega

def ripple (m : ι → ℚ) (x : ι → 𝔸) : ℝ := ∏ i, ((psi (rat m i * x i) : ℂ).re + (psi (rat m i * x i) : ℂ).im)

def signed (s : ι → Bool) (m : ι → ℚ) (i : ι) : ℚ := if s i then m i else -m i
def amp (s : ι → Bool) : ℂ := ∏ i, ⟨2⁻¹, if s i then 2⁻¹ else -2⁻¹⟩

theorem norm_amp_le_one (s : ι → Bool) : ‖amp s‖ ≤ 1 := by
  rw [amp, norm_prod]
  exact Finset.prod_le_one₀ (by simp) fun i _ => (Complex.norm_le_abs_re_add_abs_im _).trans (by split_ifs <;> norm_num [abs_div])

omit [Fintype ι] in
theorem signed_involutive (s : ι → Bool) : Function.Involutive (signed s) := fun m => funext fun i => by by_cases h : s i <;> simp [signed, h]

omit [Fintype ι] in
theorem signed_mem {s} {m : ι → ℚ} {q} : ratToFinite (signed s m) ∈ lattice ι q ↔ ratToFinite m ∈ lattice ι q := by
  simp only [mem_lattice]; exact forall_congr' fun i => by by_cases h : s i <;> simp [signed, h]

theorem norm_signed (s) (m : ι → ℚ) : ‖real (rat (signed s m))‖ = ‖real (rat m)‖ := by
  simp only [EuclideanSpace.norm_eq]; congr 2 with i; by_cases h : s i <;> simp [signed, h]

theorem psi_sum (z : ι → 𝔸) : (psi (∑ i, z i) : ℂ) = ∏ i, (psi (z i) : ℂ) := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction <;> simp [coe_psi_add, *]

theorem ripple_eq [DecidableEq ι] (m : ι → ℚ) (x) : (ripple m x : ℂ) = ∑ s, amp s * psi (-(rat (signed s m) ⬝ᵥ x)) := by
  simp only [dotProduct, ← Finset.sum_neg_distrib, psi_sum, amp, ← Finset.prod_mul_distrib, ripple, Complex.ofReal_prod]
  refine .trans (Finset.prod_congr rfl fun i _ => ?_) (Fintype.prod_sum fun i (b : Bool) =>
    (⟨2⁻¹, if b then 2⁻¹ else -2⁻¹⟩ * psi (-(algebraMap ℚ 𝔸 (if b then m i else -m i) * x i)) : ℂ))
  apply Complex.ext <;> simp [← conj_psi, -Prod.algebraMap_apply] <;> ring

theorem psi_eq_ripple [DecidableEq ι] (m : ι → ℚ) (x) : (psi (rat m ⬝ᵥ x) : ℂ) = ∑ s, amp s * ripple (signed s m) x := by
  simp only [dotProduct, psi_sum, amp, ← Finset.prod_mul_distrib, ripple, Complex.ofReal_prod]
  refine .trans (Finset.prod_congr rfl fun i _ => ?_) (Fintype.prod_sum fun i (b : Bool) => (⟨2⁻¹, if b then 2⁻¹ else -2⁻¹⟩ *
    ((fun z : ℂ => z.re + z.im) (psi (algebraMap ℚ 𝔸 (if b then m i else -m i) * x i)) : ℝ) : ℂ))
  apply Complex.ext <;> simp [← conj_psi, -Prod.algebraMap_apply] <;> ring

theorem integral_ripple [DecidableEq ι] (f : Test ι ℂ) (m) : ∫ y, ripple m y * f y = ∑ s, amp s * transform f (rat (signed s m)) := by
  simp only [ripple_eq, Finset.sum_mul, mul_assoc, transform_apply, ← integral_const_mul]
  exact integral_finsetSum _ fun s _ => (f.integrable_psi _).const_mul _

theorem hasSum_ripple (f : Test ι ℂ) {x} (h : ∀ t ≠ 0, f (rat t + x) = 0) : HasSum (fun m => ripple m x * ∫ y, ripple m y * f y) (f x) := by
  classical
  have b (m : ι → ℚ) : ‖(ripple m x : ℂ)‖ ≤ ∑ _ : ι → Bool, 1 := by
    rw [ripple_eq]; exact norm_sum_le_of_le _ fun s _ => by simpa [Circle.norm_coe] using norm_amp_le_one s
  have S (s : ι → Bool) : Summable fun m => amp s * ripple (signed s m) x * transform f (rat m) :=
    ((transform f).summable_rat.mul_left _).of_norm_bounded fun m => norm_mul_le_of_le (norm_mul_le_of_le le_rfl (b _)) le_rfl
  have e := f.poisson_shift x
  rw [tsum_eq_single 0 h, map_zero, zero_add] at e
  simp only [dotProduct_comm x, psi_eq_ripple, smul_eq_mul, Finset.sum_mul] at e
  rw [← e, Summable.tsum_finsetSum fun s _ => S s]
  refine (hasSum_sum fun s _ => (signed_involutive s).toPerm.hasSum_iff.2 (S s).hasSum).congr_fun fun m => ?_
  rw [integral_ripple, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by simp only [Function.comp_apply, Function.Involutive.coe_toPerm, signed_involutive s m]; ring

end Grand.Test.WaveIndex
