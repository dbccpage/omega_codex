import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.TopTerm
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Roots
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ExponentialSumTransport
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Correspondence
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.BlockDiagonalRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.WeilPolynomialAlgebra
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.ComplexPowerSumRoots
theorem rep (A : Multiset ℂ) (c : ℂ) : ∃ f : ℂˣ →₀ ℂ, (∀ n, 1 ≤ n → ev f n = c * psm A n) ∧ ∀ y : ℂˣ, f y = c * A.count (y : ℂ) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp [ev, psm], by simp⟩
  | cons a A ih =>
    obtain ⟨f, h1, h2⟩ := ih
    by_cases ha : a = 0
    · refine ⟨f, fun n hn => ?_, fun y => ?_⟩
      · rw [h1 n hn]; simp [psm, ha, zero_pow (by omega : n ≠ 0)]
      · rw [h2, ha, Multiset.count_cons_of_ne y.ne_zero]
    · refine ⟨Finsupp.single (Units.mk0 a ha) c + f, fun n hn => ?_, fun y => ?_⟩
      · rw [expSum_add, expSum_single, h1 n hn]; simp [psm, mul_add]
      · rw [Finsupp.add_apply, h2, Finsupp.single_apply, Multiset.count_cons]
        simp only [Units.ext_iff, Units.val_mk0, eq_comm (a := a)]
        split_ifs <;> simp [mul_add, add_comm]
theorem coef {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → Multiset ℂ) (h : Tendsto (fun n => ∑ i ∈ s, c i * psm (A i) n) atTop (𝓝 0))
    (y : ℂ) (hy : 1 ≤ ‖y‖) : ∑ i ∈ s, c i * (A i).count y = 0 := by
  choose f h1 h2 using fun i => rep (A i) (c i)
  have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
  have e1 : ∀ n, ev (∑ i ∈ s, f i) n = ∑ i ∈ s, ev (f i) n := fun n => by
    clear h
    induction s using Finset.induction_on with
    | empty => simp [ev]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, expSum_add, ih]
  have e2 : (∑ i ∈ s, f i) (Units.mk0 y hy0) = ∑ i ∈ s, c i * (A i).count y := by simp [h2]
  rw [← e2]
  by_contra hne
  have hp := half_pos (norm_pos_iff.2 hne)
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 ((h.norm.eventually (gt_mem_nhds (by simpa using hp : ‖(0 : ℂ)‖ < ‖(∑ i ∈ s, f i) (Units.mk0 y hy0)‖ / 2))).and (eventually_ge_atTop 1))
  have := e3_holds (∑ i ∈ s, f i) _ n₀ (fun n h' => by rw [e1]; simp only [h1 _ n (hn n h').2]; exact (hn n h').1.le) _ (Finsupp.mem_support_iff.2 hne)
  have := this.2 (le_antisymm this.1 hy)
  linarith
theorem powerSum_map_mul_left {K : Type} [Field K] (A : Multiset K) (x : K) (n : ℕ) : psm (A.map (x * ·)) n = x ^ n * psm A n := by
  simp [psm, mul_pow, Multiset.sum_map_mul_left]
theorem powerSum_map_ringHom {K L : Type} [Field K] [Field L] (f : K →+* L) (A : Multiset K) (n : ℕ) : psm (A.map f) n = f (psm A n) := by
  simp [psm, map_multiset_sum]
theorem norm_powerSum_le_card (A : Multiset ℂ) (h : ∀ a ∈ A, ‖a‖ ≤ 1) (n : ℕ) : ‖psm A n‖ ≤ A.card := by
  refine (norm_multiset_sum_le _).trans ?_
  have := Multiset.sum_le_card_nsmul ((A.map (· ^ n)).map (‖·‖)) 1 (by
    simp only [Multiset.map_map, Multiset.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    simpa using pow_le_one₀ (norm_nonneg _) (h a ha))
  simpa using this
theorem bd (A : Multiset ℂ) (C r : ℝ) (hr : 0 ≤ r) (h : ∀ n, 1 ≤ n → ‖psm A n‖ ≤ C * r ^ n) : ∀ a ∈ A, ‖a‖ ≤ r := by
  intro a ha
  by_contra hlt
  push Not at hlt
  have h0 : 0 < ‖a‖ := hr.trans_lt hlt
  have ha0 := norm_pos_iff.1 h0
  have := coef {()} (fun _ => 1) (fun _ => A.map (a⁻¹ * ·)) (by
    simp only [Finset.sum_singleton, one_mul, powerSum_map_mul_left]
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr h0.le) ((div_lt_one h0).2 hlt)).const_mul C)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [norm_mul, norm_pow, norm_inv, div_pow, inv_pow, ← mul_div_assoc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h n hn) (by positivity)) 1 (by simp)
  simp only [Finset.sum_singleton, one_mul, Nat.cast_eq_zero, Multiset.count_eq_zero] at this
  exact this (Multiset.mem_map.2 ⟨a, ha, inv_mul_cancel₀ ha0⟩)
theorem eq_of (A B : Multiset ℂ) (hA : ∀ a ∈ A, 1 ≤ ‖a‖) (hB : ∀ a ∈ B, 1 ≤ ‖a‖) (h : Tendsto (fun n => psm A n - psm B n) atTop (𝓝 0)) : A = B := by
  ext y
  by_cases hy : 1 ≤ ‖y‖
  · have := coef Finset.univ ![1, -1] ![A, B] (by simpa [sub_eq_add_neg] using h) y hy
    simpa [add_neg_eq_zero] using this
  · rw [Multiset.count_eq_zero.2 fun h => hy (hA y h), Multiset.count_eq_zero.2 fun h => hy (hB y h)]

variable {E : Type} [Field E] [IsAlgClosed E] (io : E →+* ℂ) {ι : Type} [Fintype ι] [DecidableEq ι]
def rt (M : Matrix ι ι E) : Multiset ℂ := M.charpoly.roots.map io
theorem powerSum_roots_eq_trace_pow (M : Matrix ι ι E) {n : ℕ} (hn : 1 ≤ n) : psm (rt io M) n = io (M ^ n).trace := by
  rw [rt, powerSum_map_ringHom, psm, CharpolyRootsOfBlocks.psum_eq M n hn]
theorem card_complexEigenvalues (M : Matrix ι ι E) : (rt io M).card = Fintype.card ι := by
  rw [rt, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
theorem zero_notMem {M N : Matrix ι ι E} (h : M * N = 1) : 0 ∉ M.charpoly.roots := fun h0 => by
  have := congrArg det h
  rw [det_mul, det_eq_prod_roots_charpoly, Multiset.prod_eq_zero h0] at this
  simp at this
theorem complexEigenvalues_of_mul_eq_one {M N : Matrix ι ι E} (h : M * N = 1) : rt io N = (rt io M).map (·⁻¹) := by
  have e : ∀ M : Matrix ι ι E, rt io M = (M.map io).charpoly.roots := fun M => by
    rw [charpoly_map, rt, (IsAlgClosed.splits _).roots_map]
  have h' : M.map io * N.map io = 1 := by rw [← Matrix.map_mul, h]; simp
  have hu : IsUnit (M.map io).det := isUnit_det_of_right_inverse h'
  rw [e, e, ← inv_eq_right_inv h', charpoly_inv _ ((isUnit_iff_isUnit_det _).2 hu), ← reverse_charpoly, ← roots_reverse_eq_map_inv _ (charpoly_monic _)]
  · rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.roots_C_mul]
    simpa using hu.ne_zero
  · intro h0; apply hu.ne_zero; rw [det_eq_sign_charpoly_coeff, h0, mul_zero]
variable {G : Type} [Group G]
def HasUnitCircleRoots (M : Matrix ι ι E) : Prop := ∀ a ∈ rt io M, ‖a‖ = 1
variable {io}
theorem unitEigenvalues_inv (Φ : G →* Matrix ι ι E) {g : G} (h : HasUnitCircleRoots io (Φ g)) : HasUnitCircleRoots io (Φ g⁻¹) := by
  rw [HasUnitCircleRoots, complexEigenvalues_of_mul_eq_one io (M := Φ g) (by rw [← map_mul]; simp)]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  simp [h b hb]
theorem trace_inv_eq_star_trace_of_unitEigenvalues (Φ : G →* Matrix ι ι E) {g : G} (h : HasUnitCircleRoots io (Φ g)) : io (Φ g⁻¹).trace = star (io (Φ g).trace) := by
  rw [← pow_one (Φ g⁻¹), ← pow_one (Φ g), ← powerSum_roots_eq_trace_pow io _ le_rfl, ← powerSum_roots_eq_trace_pow io _ le_rfl, complexEigenvalues_of_mul_eq_one io (M := Φ g) (by rw [← map_mul]; simp)]
  refine Eq.trans ?_ (powerSum_map_ringHom (starRingEnd ℂ) _ 1)
  exact congrArg (psm · 1) (Multiset.map_congr rfl fun a ha => Complex.inv_eq_conj (h a ha))
theorem norm_trace_pow_le_card {M : Matrix ι ι E} (h : HasUnitCircleRoots io M) {n : ℕ} (hn : 1 ≤ n) : ‖io (M ^ n).trace‖ ≤ Fintype.card ι := by
  rw [← powerSum_roots_eq_trace_pow io M hn, ← card_complexEigenvalues io M]; exact norm_powerSum_le_card _ (fun a ha => (h a ha).le) n
theorem unitEigenvalues_of_trace_pow_bounded (Φ : G →* Matrix ι ι E) {g : G} (C : ℝ) (h : ∀ n, 1 ≤ n → ‖io (Φ (g ^ n)).trace‖ ≤ C ∧ ‖io (Φ (g⁻¹ ^ n)).trace‖ ≤ C) : HasUnitCircleRoots io (Φ g) := by
  have e : Φ g * Φ g⁻¹ = 1 := by rw [← map_mul]; simp
  intro a ha
  have h1 := bd (rt io (Φ g)) C 1 zero_le_one (fun n hn => by rw [powerSum_roots_eq_trace_pow io _ hn, ← map_pow]; simpa using (h n hn).1) a ha
  have h2 := bd (rt io (Φ g⁻¹)) C 1 zero_le_one (fun n hn => by rw [powerSum_roots_eq_trace_pow io _ hn, ← map_pow, one_pow, mul_one]; exact (h n hn).2) a⁻¹
    (by rw [complexEigenvalues_of_mul_eq_one io e]; exact Multiset.mem_map_of_mem _ ha)
  have h0 : a ≠ 0 := by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact (map_ne_zero io).2 fun h => zero_notMem e (h ▸ hb)
  rw [norm_inv, inv_le_one₀ (norm_pos_iff.2 h0)] at h2
  exact le_antisymm h1 h2
theorem zero_notMem_complexEigenvalues (Φ : G →* Matrix ι ι E) (g : G) : 0 ∉ rt io (Φ g) := fun h => by
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 h
  exact zero_notMem (M := Φ g) (N := Φ g⁻¹) (by rw [← map_mul]; simp) ((map_eq_zero io).1 e ▸ hb)
theorem unitEigenvalues_of_trace_eq_add {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (Φ : G →* Matrix ι ι E) (Φ₁ : G →* Matrix κ κ E) (Φ₂ : G →* Matrix μ μ E)
    (h : ∀ g, (Φ g).trace = (Φ₁ g).trace + (Φ₂ g).trace) {g : G} (hg : HasUnitCircleRoots io (Φ g)) : HasUnitCircleRoots io (Φ₁ g) ∧ HasUnitCircleRoots io (Φ₂ g) := by
  have := (localSystem_roots_holds ℂ (rt io (Φ g)) (rt io (Φ₁ g) + rt io (Φ₂ g)) (zero_notMem_complexEigenvalues Φ g) (by simp [zero_notMem_complexEigenvalues])).2 1 fun n hn => by
    rw [Multiset.map_add, Multiset.sum_add]
    exact (powerSum_roots_eq_trace_pow io _ hn).trans (by rw [← map_pow, h, map_add, map_pow, map_pow, ← powerSum_roots_eq_trace_pow io _ hn, ← powerSum_roots_eq_trace_pow io _ hn]; rfl)
  exact ⟨fun a ha => hg a (this ▸ Multiset.mem_add.2 (Or.inl ha)), fun a ha => hg a (this ▸ Multiset.mem_add.2 (Or.inr ha))⟩
end PadicSections.G.FunctionFieldLanglands.ComplexPowerSumRoots
