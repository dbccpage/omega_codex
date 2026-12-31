import Gln.GaussianModel.AllRanks.Growth.SecondFamily
import Gln.GaussianModel.AllRanks.Growth.ShortDirectionModel
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals
import Gln.GaussianModel.AllRanks.Growth.FarPointCount

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Finset Real Function Far NumberField
open GaussianFoundations.Integers (constants primesIn mem_primesIn)

variable {τ : Scale} {L : Lin} [World L] [HasCopies L] {W : AllFields τ L} {n N : ℕ} [HasField n] [NeZero n] {Y : FarRule L n Unit} {K : ℝ}

omit [NeZero n] in
variable (n) in
theorem eventually_primes : ∀ᶠ m : ℝ in atTop, ∀ᶠ Z : ℝ in atTop, ∃ P : Finset Nat.Primes, (∀ p ∈ P, SplitsIn (Fld n) (p : Nat.Primes)) ∧ (∀ p ∈ P, ((p : ℕ) : ℝ) ∈ Set.Icc Z (3 * Z)) ∧
    Z / m ≤ ∑ p ∈ P, log (p : ℕ) := by
  classical
  obtain ⟨c, c0, many⟩ := FPrime.exists_le_sum_splits (Fld n)
  filter_upwards [tendsto_inv_atTop_zero.eventually_le_const (mul_pos c0 one_pos)] with m big
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually (many 1 one_pos)] with Z Z0 h
  have within (p) (m : p ∈ primesIn 1 (log Z)) : ((p : ℕ) : ℝ) ∈ Set.Icc Z (3 * Z) := by
    have ⟨⟨a, b⟩, _⟩ := And.intro (mem_primesIn.1 m) p.2.pos
    rw [log_lt_iff_lt_exp (by positivity), exp_add, exp_log Z0] at b
    exact ⟨(log_le_log_iff Z0 (by positivity)).1 a, by nlinarith [exp_one_lt_d9]⟩
  refine ⟨{p ∈ primesIn 1 (log Z) | SplitsIn (Fld n) (p : Nat.Primes)}, fun _ m => (mem_filter.1 m).2, fun p m => within p (mem_filter.1 m).1, ?_⟩
  grw [div_eq_mul_inv, big, h, mul_sum]; gcongr with p m
  grw [← mul_comm_div, div_le_one_of_le₀ (within p (mem_filter.1 m).1).1 (by positivity), one_mul]

omit [NeZero n] [HasCopies L] in
theorem exists_selects {p} (𝕜 : Residue W p) (h : SplitsIn (Fld n) p) : ∃ σ : 𝓞 (Fld n) →+* _, Selects 𝕜 σ :=
  (h.exists_res (𝕜.num.comp (embeddingInAlgebraicClosure₂ n))).imp fun _ h c => ⟨(h c).1, fun z => by simpa [z] using (h c).2⟩

section Numbers

omit [NeZero n] [HasField n]
variable {m E X Z : ℝ} {k : ℕ} (m1 : 1 ≤ m)
include m1

theorem height_le {C B : ℝ} (E1 : 1 ≤ E) (X1 : 1 ≤ X) (K1 : 1 ≤ K) (C1 : 1 ≤ C) (B0 : 0 ≤ B) (a : 2 + B ≤ m) (b : 145 * C * K ^ 2 ≤ m) (c : log (E ^ n) ≤ m) {ξ} (d : exp ξ ≤ E ^ n) :
    C * exp ξ * (K * X ^ n * K) * (K ^ 2 + log (2 + B * (m ^ 142 * E ^ n))) ≤ m ^ 143 * (E * X) ^ n := by
  have one := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 142) m1) (one_le_pow₀ (n := n) E1)
  have : K ^ 2 + log (2 + B * (m ^ 142 * E ^ n)) ≤ 145 * m := by
    grw [show 2 + B * (m ^ 142 * E ^ n) ≤ m ^ 143 * E ^ n by nlinarith only [one, a], log_mul (by positivity) (by positivity), c, log_pow]
    grw [← C1] at b
    push_cast; linarith [log_le_self (zero_le_one.trans m1)]
  calc _ ≤ 145 * C * K ^ 2 * m * (E * X) ^ n := by grw [this, d, mul_pow]; linarith only
    _ ≤ _ := by grw [b, ← sq, pow_le_pow_right₀ m1 (by norm_num : 2 ≤ 143)]

theorem deep_le {S : ℝ} (K1 : 1 ≤ K) (Z0 : 0 < Z) (b : 1450 * K ^ 2 ≤ m) (card : k ≤ m) (heavy : m ^ 296 * Z / m ≤ S) :
    m ^ 143 * Z * (2 * (m ^ 10) ^ 6 + 1 + 2 * k / (m ^ 70)⁻¹) ≤ (m ^ 10)⁻¹ * ((m ^ 70)⁻¹ / (2 * K ^ 2) * S) := by
  have : 2 * (m ^ 10) ^ 6 + 1 + 2 * k / (m ^ 70)⁻¹ ≤ 5 * m ^ 71 := by
    grw [card, div_inv_eq_mul]; linarith only [pow_le_pow_right₀ m1 (by norm_num : 60 ≤ 71), one_le_pow₀ (n := 71) m1]
  grw [this, ← heavy]; field_simp; nlinarith only [b, m1]

theorem errors_le (card : k ≤ m) : (18 * n + 11 + m ^ 5 + 17) * (m ^ 10)⁻¹ + 2 * k * (18 * n + 11 + 5) / m ^ 5 ≤ (54 * n + 61) / m ^ 4 := by
  grw [card]; field_simp; nlinarith [pow_le_pow_right₀ m1 (by norm_num : 5 ≤ 6), one_le_pow₀ (n := 6) m1, n.cast_nonneg (α := ℝ)]

end Numbers

open Classical in
theorem exists_reduction (bd : ∀ x ∈ Y.labels, Bounded N K x) (K1 : 1 ≤ K) (ne : N ≠ 0) {ρ} (𝒞 : Counter Y ρ) {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (F : Factors I Y.sites) (ξ : I → ℝ) {g : J → _} {α : J → Fin n → 𝓞 (Fld n)} {X Z a A B H ε : ℝ} {P : Finset Nat.Primes} (ξ0 : 0 ≤ ξ) (a0 : 0 ≤ a) (la : a ≤ 𝒞.slack) (A0 : 0 < A) (lA : A ≤ 𝒞.slack)
    (B0 : 0 ≤ B) (H0 : 0 < H) (e0 : 0 < ε) (shaped : ∀ b, Shaped X (g b)) (good : ∀ b, 𝒞.Good W a ⟨g b, intDir (α b)⟩)
    (size : ∀ b i, house (α b i : Fld n) ≤ B * X ^ (frank n - 1)) (inj : ∀ b, ∀ t ∈ cube n (2 * (K * X)), α b ⬝ᵥ (t ·) = 0 → t = 0)
    (tall : ∀ i, smallConst n * exp (ξ i) * (K * X ^ n * K) * (K ^ 2 + log (2 + (n * B * K) ^ fdeg n)) ≤ H)
    (large : ∀ p ∈ P, N < (p : ℕ) ∧ smallConst n * X ^ n < (p : ℕ)) (splits : ∀ p ∈ P, SplitsIn (Fld n) (p : Nat.Primes))
    (apart : ∀ b, ∀ p ∈ P, ∀ σ : _ →+* ZMod (p : Nat.Primes), ∀ t ∈ cube n Z, σ (α b ⬝ᵥ (t ·)) = 0 → t = 0)
    (deep : H * (2 * 𝒞.width + 1 + 2 * Fintype.card I / 𝒞.depth) ≤ 𝒞.δ * (𝒞.depth / (2 * K ^ 2) * ∑ p ∈ P, log (p : ℕ))) :
    ∃ p ∈ P, ∃ (𝕜 : Residue W p) (σ : _) (R : Type) (_ : Fintype R) (g' : R → _) (β : R → Fin n → ℤ), Selects 𝕜 σ ∧ (∀ b, Lifts (g' b) (β b) σ) ∧ Fintype.card R ≤ Fintype.card J ∧
      (∀ b, Shaped X (g' b) ∧ Separates Z (β b · : _ → ZMod p) ∧ ∀ i, 𝒞.Regular 𝕜.neutral A (𝕜.farModel (g' b) (β b) (exp (ξ i)))) ∧
      rk (univ.inf fun b => F.kernel 𝕜.neutral fun i => 𝕜.farModel (g' b) (β b) (exp (ξ i))) ≤ rk (univ.inf fun b => F.far W ξ ⟨g b, intDir (α b)⟩) + ε +
        Fintype.card J * (((a + A + 17) * 𝒞.δ + 2 * Fintype.card I * (a + 5) / A) * unit I ρ) := by
  choose u bij small keeps using fun b i => exists_small_model W (fun x m => (bd x m).box) ne (shaped b) B0 (size b) (inj b) (ξ i)
  let T b i (η : ℝ) : FarModel L n := fun w l => (u b i w).image ((FarPoint.model W ⟨g b, intDir (N • α b)⟩).scale η w l)
  have close (b i η) : Close Y.labels 0 ((FarPoint.model W ⟨g b, intDir (α b)⟩).scale η) (T b i η) := .of_alike fun w =>
    (alike_smul (W := W) (g := g b) (α := intDir (α b)) (Nat.cast_ne_zero.2 ne) η w).trans (by
      rw [show (N : Motives.Qbar) • intDir (α b) = intDir (N • α b) by funext; simp [intDir]]
      exact (Alike.image (bij b i w) _).symm)
  have neutral : IsNeutral (constants L).incl := fun _ _ => (constants L).incl_mem
  have h0 := 𝒞.depth_pos
  have pos (p : Nat.Primes) : 0 < 𝒞.depth / (2 * K ^ 2) * log (p : ℕ) := mul_pos (by positivity) (log_prime_pos p)
  simp only [mul_sum _ _ (𝒞.depth / _)] at deep
  obtain ⟨p, mem, R, ok, first⟩ := F.exists_prime (W := W) (T := fun b i => T b i (ξ i)) neutral pos (fun b i => (good b _).congr (close _ _ _)) la H0
    (fun b i x m => (small b i x.1 x.2 m).mono (tall i) le_rfl) (bad := fun _ _ => False) (by simp [H0.le]) deep
  have zero (i) : ξ i + (0 : ℕ) * log (p : ℕ) = ξ i := by simp
  obtain ⟨𝕜, S, reg, second⟩ := F.exists_residue (W := W) (p := p) (T := fun (b : R) i m => T b i (ξ i + m * log (p : ℕ))) neutral (pos p)
    (fun b i _ => (good b _).congr (close _ _ _)) la A0 lA (fun b i m x k => by
      rw [zero]
      exact (keeps b i x.1 p _ (pos p) (large p mem).2 _ _).trans ((lucas_model W (θ := 𝒞.depth / (2 * K ^ 2)) (fun x m => (bd x m).box) ne (shaped b) _ (large p mem).1
        (Reduction.posDiv_prime (primeDivisorsOfAllFields W) p (pos p)) (by positivity) (prime_mono (primeDivisorsOfAllFields W) p (by grw [← one_le_exp (ξ0 i), mul_one]))
        ((splits p mem).fermat _ (Reduction.posDiv_prime (primeDivisorsOfAllFields W) p (pos p)).nonneg le_rfl) m x k).trans_eq (by field_simp)))
    (fun b i => by rw [zero]; exact (ok b b.2).2 i) e0
  have inv : (N : ZMod p) ≠ 0 := Mirror.natCast_ne_zero ne (mod_cast (large p mem).1)
  obtain ⟨σ, sel⟩ := exists_selects 𝕜 (splits p mem)
  have far (b i) := close_farModel 𝕜 sel (α := fun k => (σ ((N • α b) k)).val) (β := N • α b) (fun _ => by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    (fun x m => (bd x m).level) inv (shaped b).integral (ξ i) (bij b i)
  refine ⟨p, mem, 𝕜, σ, S, inferInstance, fun b => g b, fun b k => (σ ((N • α b) k)).val, sel, fun b => ⟨N • α b, by convert nsmul_mem (good b).linear N using 1; ext; simp [intDir],
    fun _ => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩, (Fintype.card_subtype_le _).trans (Fintype.card_subtype_le _),
    fun b => ⟨shaped b, fun t m z => apart b p mem σ t m ?_, fun i => (reg b b.2 i).congr (far b i)⟩, ?_⟩
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at z
    simpa [dotProduct, mul_assoc, ← mul_sum, inv] using z
  simp only [zero] at second
  rw [univ_eq_attach, R.inf_attach fun b => red _ (F.kernel _ fun i => T b i (ξ i))] at second
  rw [inf_congr rfl fun (b : S) _ => (F.kernel_congr _ (far b)).symm, inf_congr (f := fun b => F.far W ξ _) rfl fun b _ => F.kernel_congr _ fun i => close b i (ξ i), univ_eq_attach]
  refine (congrArg rk (S.inf_attach _)).trans_le (second.trans ?_)
  have ⟨_, _⟩ := And.intro 𝒞.δ_pos (unit_pos I 𝒞.ρ_pos)
  grw [first, Fintype.card_coe, R.card_le_univ]; linarith only

theorem eventually_reduction (bd : ∀ x ∈ Y.labels, Bounded N K x) (K1 : 1 ≤ K) (ne : N ≠ 0) : ∀ᶠ m : ℝ in atTop, ∀ {ρ} (𝒞 : Counter Y ρ) {I : Type} [Fintype I] [Nonempty I]
    (F : Factors I Y.sites) {ξ : I → ℝ} {E : ℝ}, 𝒞.IsFar W → 𝒞.δ = (m ^ 10)⁻¹ → 𝒞.width = (m ^ 10) ^ 6 → 𝒞.slack = m ^ 6 → Fintype.card I ≤ m → 1 ≤ E → log (E ^ n) ≤ m →
    (∀ i, exp (ξ i) ∈ Set.Icc 1 (E ^ n)) → ∀ᶠ X in atTop, ∀ (Λ) (x : Fin Λ → FarPoint n), (∀ b, Shaped X (x b).g ∧ 𝒞.Good W 2 (x b)) →
    ∃ (p : Nat.Primes) (𝕜 : Residue W p) (σ : _) (R : Type) (_ : Fintype R) (g : R → _) (β : R → Fin n → ℤ), Selects 𝕜 σ ∧ (∀ b, Lifts (g b) (β b) σ) ∧ Fintype.card R ≤ Λ ∧
      ((p : ℕ) : ℝ) ∈ Set.Icc (m ^ 296 * (E * X) ^ n) (3 * (m ^ 296 * (E * X) ^ n)) ∧
      (∀ b, Shaped X (g b) ∧ Separates (E * X) (β b · : _ → ZMod p) ∧ ∀ i, 𝒞.Regular 𝕜.neutral (m ^ 5) (𝕜.farModel (g b) (β b) (exp (ξ i)))) ∧
      rk (univ.inf fun b => F.kernel 𝕜.neutral fun i => 𝕜.farModel (g b) (β b) (exp (ξ i))) ≤ rk (univ.inf fun b => F.far W ξ (x b)) + unit I ρ +
        Λ * ((2 * n + 1) * 𝒞.step I + (54 * n + 61) / m ^ 4 * unit I ρ) := by
  obtain ⟨⟨K₀, -, slides⟩, C, -, short⟩ := And.intro (exists_slides W Y) (Factors.exists_short (W := W) n)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop K₀, eventually_ge_atTop C, eventually_gt_atTop (smallConst n), eventually_ge_atTop ((3 * (4 * K)) ^ n),
    eventually_ge_atTop (2 + n * K), eventually_ge_atTop (1450 * K ^ 2), eventually_ge_atTop (2 + (n * K) ^ fdeg n), eventually_ge_atTop (145 * smallConst n * K ^ 2),
    eventually_gt_atTop ((n : ℝ) ^ fdeg n), eventually_primes n] with m three b1 b2 b3 b4 b5 b6 b7 b8 b9 primes ρ 𝒞 I _ _ F ξ E far eδ ew es card E1 logE range
  have m1 : 1 ≤ m := by linarith only [three]
  have pow (k : ℕ) (h : k ≠ 0 := by norm_num) := le_self_pow₀ m1 h
  have eh : 𝒞.depth = (m ^ 70)⁻¹ := by rw [Counter.depth, eδ, ew]; field_simp
  have slack : 18 * n + 11 ≤ 𝒞.slack := by
    grw [es, pow_succ, ← pow_le_pow_left₀ (by norm_num) three, ← b5, ← K1]; linarith only [n.cast_nonneg (α := ℝ)]
  have lim : Tendsto (fun X => m ^ 296 * (E * X) ^ n) atTop atTop :=
    ((tendsto_pow_atTop (NeZero.ne n)).comp (tendsto_id.const_mul_atTop (by positivity))).const_mul_atTop (by positivity)
  filter_upwards [slides 𝒞 far, eventually_ge_atTop 1, lim.eventually_gt_atTop N, lim.eventually primes] with X slides X1 large ⟨P, splits, within, heavy⟩ Λ x h
  have Z1 := one_le_mul_of_one_le_of_one_le E1 X1
  obtain ⟨α, ok, first⟩ := exists_replace univ fun b _ => short (F := F) (ξ := ξ) (ν := m ^ 142 * (E * X) ^ n) (h b).1
    (fun _ _ a l β Z S many => slides _ (h b).1 F ξ _ range a l β Z S (many.trans' (by grw [b1, card, eh]; exact le_of_eq (by rw [mul_pow]; field_simp))))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ m1) (one_le_pow₀ Z1)) (h b).2 slack (cube n (4 * K * (E * X)))
    (by grw [(card_cube (by nlinarith only [K1, Z1])).2, ← mul_assoc 3, mul_pow, b4, ← pow 142])
  replace ok (b) := ok b (mem_univ b)
  obtain ⟨A, A0, root⟩ : ∃ A > 0, A ^ fdeg n = m ^ 142 := ⟨_, by positivity, rpow_inv_natCast_pow (x := m ^ 142) (by positivity) (NeZero.ne _)⟩
  have size (b i) : house (α b i : Fld n) ≤ A * (E * X) ^ (frank n - 1) := le_of_pow_le_pow_left₀ (NeZero.ne n) (by positivity) <| by
    grw [(ok b).2.2, b2.trans (pow 142), mul_pow (m ^ 142), mul_pow A, ← mul_assoc, mul_pow_sub_one (NeZero.ne _), pow_right_comm (E * X), ← root, ← pow_mul' A, fieldRank_mul_finrank]
  have inj (b) {R} (l : R ≤ 4 * K * (E * X)) (t) (m : t ∈ cube n R) := (ok b).2.1 t (mem_cube.2 fun i => (mem_cube.1 m i).trans l)
  have u0 := unit_pos I 𝒞.ρ_pos
  obtain ⟨p, mem, 𝕜, σ, R, _, g, β, sel, lifts, few, reg, second⟩ := exists_reduction bd K1 ne 𝒞 F ξ (Z := E * X) (A := m ^ 5) (B := A * E ^ frank n) (H := m ^ 143 * (E * X) ^ n) (P := P)
    (fun i => one_le_exp_iff.1 (range i).1) (by positivity) slack (by positivity) ((pow_le_pow_right₀ m1 (by norm_num)).trans es.ge) (by positivity) (by positivity) u0 (fun b => (h b).1)
    (fun b => (ok b).1) (fun b i => by grw [size, mul_pow, pow_le_pow_right₀ E1 ((frank n).sub_le 1), mul_assoc]) (fun b => inj b (by grw [← E1]; nlinarith only [K1, X1]))
    (fun i => by
      rw [mul_right_comm (n : ℝ) _ K, mul_pow (n * K), mul_pow A, root, ← pow_mul, fieldRank_mul_finrank]
      exact height_le m1 E1 X1 K1 (one_le_smallConst n) (by positivity) b7 b8 logE (range i).2) (fun p k => ⟨Nat.cast_lt.1 (large.trans_le (within p k).1),
      (within p k).1.trans_lt' (by grw [← pow 296, ← E1, one_mul]; gcongr)⟩) splits
    (fun b p k σ t mem z => inj b (le_mul_of_one_le_left (by positivity) (by linarith only [K1])) t mem (site_eq_zero (R := 1) (size b) (by rwa [one_mul]) ((within p k).1.trans_lt' (by
      rw [mul_one, mul_pow _ A, root, show m ^ 296 = m ^ 154 * m ^ 142 by ring]; gcongr; exact b9.trans_le (pow 154))) z))
    (by rw [eh, eδ, ew]; exact deep_le m1 K1 (by positivity) b6 card heavy)
  rw [Fintype.card_fin] at few second
  refine ⟨p, 𝕜, σ, R, _, g, β, sel, lifts, few, within p mem, reg, ?_⟩
  grw [second, first, card_fin, eδ, ← errors_le m1 card]; linarith only

def countExp (n : ℕ) [HasField n] : ℕ := 296 * secondExp n + 3

theorem Rule.Gives.isCounted {A : (Sht W n).Sub Unit} (gives : Y.Gives A) (lip : Y.Lipschitz) (proper : A ≠ ⊤) : IsCounted Y A (countExp n) (2 * (frank n - 1)) := by
  obtain ⟨N, K, ne, K1, bd⟩ := lip.exists_bounded
  have ⟨ρ0, n0⟩ := And.intro (corank_pos proper) (n.cast_nonneg (α := ℝ))
  filter_upwards [eventually_reduction (W := W) bd K1 ne, (tendsto_pow_atTop (n := 296) (by norm_num)).eventually (count_residue W bd K1 ne),
    (tendsto_pow_atTop (n := 10) (by norm_num)).eventually (gives.eventually_counter proper), eventually_unit_le ρ0, eventually_ge_atTop (43 / (1 - rk A)),
    eventually_ge_atTop (162 * n + 97 : ℝ)] with m reduction count counter small b1 b2 I _ _ F ξ D card logD range
  have three : 3 ≤ m := by linarith only [b2, n0]
  have m1 : 1 ≤ m := by linarith only [three]
  have pow (a b : ℕ) (h : a ≤ b := by norm_num) := pow_le_pow_right₀ m1 h
  have D1 := (range (Classical.arbitrary I)).1.trans (range _).2
  obtain ⟨E, E1, rfl⟩ : ∃ E ≥ 1, E ^ n = D := ⟨_, one_le_rpow D1 (by positivity), rpow_inv_natCast_pow (by positivity) (NeZero.ne n)⟩
  obtain ⟨𝒞, far, eδ, ew, es⟩ := counter m m1 (m ^ 6) <| by
    grw [pow_succ' m 9, ← mul_assoc, ← (div_le_iff₀' ρ0).1 b1]; linarith only [pow 7 9, pow 1 9]
  refine ⟨_, far.eventually_good, fun Λ => ?_⟩
  have eh : 𝒞.depth = (m ^ 70)⁻¹ := by rw [Counter.depth, eδ, ew]; field_simp
  filter_upwards [reduction 𝒞 F far eδ ew es card E1 logD range, count 𝒞 F (A := m ^ 5) far
    ⟨(inv_anti₀ (by positivity) (pow 70 296)).trans eh.ge, eh.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ m1))⟩
    (by positivity) (by nlinarith only [es, pow 0 5, b2, n0]) (card.trans (le_self_pow₀ m1 (by norm_num))) E1 range Λ] with X reduction count x h
  obtain ⟨p, 𝕜, σ, R, _, g, β, sel, lifts, few, size, reg, first⟩ := reduction Λ x h
  replace count := count 𝕜 g β sel lifts few size reg
  have u0 := unit_pos I 𝒞.ρ_pos
  replace small := (div_le_iff₀' (by positivity)).2 (small I card)
  have step : 𝒞.step I ≤ 36 / m ^ 4 * unit I ((1 - rk A) * (1 + m⁻¹)) := by rw [Counter.step, es, eδ]; gcongr ?_ * _; field_simp; linarith only [pow 0 6]
  have one := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := secondExp n) (one_le_pow₀ (n := 296) m1)) (one_le_pow₀ (n := 2 * (frank n - 1)) D1)
  rw [countExp, pow_add, pow_mul m, mul_right_comm _ (m ^ 3)]
  generalize (m ^ 296) ^ secondExp n * (E ^ n) ^ (2 * (frank n - 1)) = ν at count one ⊢
  generalize unit I ((1 - rk A) * (1 + m⁻¹)) = u at count first step small u0
  grw [step] at count first
  calc _ ≤ ν * u * 3 + Λ * ((162 * n + 97) / m ^ 4 * u) := by linear_combination count + first + u * one
    _ ≤ ν * u * m + Λ * (m / m ^ 4 * u) := by gcongr
    _ ≤ _ := by grw [← small]; exact le_of_eq (by field_simp)

end Grand.Growth
