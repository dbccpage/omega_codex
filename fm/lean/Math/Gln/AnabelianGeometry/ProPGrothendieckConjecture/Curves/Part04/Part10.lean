import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} {r : ℝ}
include na
theorem abv_add_le_of_le_of_le (h : v a ≤ r) (k : v b ≤ r) : v (a + b) ≤ r := (na a b).trans (max_le h k)
theorem abv_add_lt_of_lt_of_lt (h : v a < r) (k : v b < r) : v (a + b) < r := (na a b).trans_lt (max_lt h k)
theorem abv_sub_le_of_le_of_le (h : v a ≤ r) (k : v b ≤ r) : v (a - b) ≤ r := sub_eq_add_neg a b ▸ abv_add_le_of_le_of_le na h (v.map_neg b ▸ k)
theorem abv_sub_lt_of_lt_of_lt (h : v a < r) (k : v b < r) : v (a - b) < r := sub_eq_add_neg a b ▸ abv_add_lt_of_lt_of_lt na h (v.map_neg b ▸ k)
theorem abv_eq_of_abv_sub_lt₂ (h : v (a - b) < v b) : v a = v b :=
  le_antisymm (by simpa using abv_add_le_of_le_of_le na h.le le_rfl) (not_lt.1 fun k => by simpa using abv_sub_lt_of_lt_of_lt na k h)
theorem abv_multiset_sum_induction {I : Type} {g : I → F} {R : ℝ → Prop} (h0 : R 0) (S : Multiset I) (m : ∀ x y, x ≤ y → R y → R x) (h : ∀ i ∈ S, R (v (g i))) : R (v (S.map g).sum) :=
  Multiset.sum_induction (fun a => R (v a)) _ (fun a b u w => m _ _ (na a b) (by rcases max_choice (v a) (v b) with e | e <;> rwa [e])) (by simpa using h0) (by simpa using h)
def integralElementsSubring₂ : Subring F := ⟨⟨⟨⟨{a | v a ≤ 1}, fun {a b} h k => (v.map_mul a b).trans_le (mul_le_one₀ h (v.nonneg _) k)⟩, v.map_one.le⟩, abv_add_le_of_le_of_le na, v.map_zero.trans_le zero_le_one⟩, fun {a} h => (v.map_neg a).trans_le h⟩
theorem abv_pow_sub_pow_le_abv_sub (h : v a ≤ 1) (k : v b ≤ 1) (n : ℕ) : v (a ^ n - b ^ n) ≤ v (a - b) := by
  obtain ⟨c, e⟩ := sub_dvd_pow_sub_pow (⟨a, h⟩ : integralElementsSubring₂ na) ⟨b, k⟩ n
  rw [show a ^ n - b ^ n = (a - b) * c from congrArg Subtype.val e, v.map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) c.2
theorem abv_add_pow_sub_pow_sub_pow_le_abv_prime {p : ℕ} (pp : p.Prime) (h : v a ≤ 1) (k : v b ≤ 1) : v ((a + b) ^ p - a ^ p - b ^ p) ≤ v p := by
  obtain ⟨c, e⟩ := exists_add_pow_prime_eq pp (⟨a, h⟩ : integralElementsSubring₂ na) ⟨b, k⟩
  rw [show (a + b) ^ p = a ^ p + b ^ p + p * a * b * c from congrArg Subtype.val e, show ∀ x y z : F, x + y + z - x - y = z from fun _ _ _ => by ring, mul_assoc, mul_assoc, v.map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) ((integralElementsSubring₂ na).mul_mem h (mul_mem k c.2))
theorem exists_one_add_pow_prime_eq₂ {p : ℕ} (pp : p.Prime) (h : v a ≤ 1) : ∃ c, v c ≤ 1 ∧ (1 + a) ^ p = 1 + a ^ p + p * a * (1 + a * c) := by
  obtain ⟨c, e⟩ := exists_add_pow_prime_eq pp (1 : ℤ[X]) X
  have k := congrArg (coeff · 1) e
  simp only [coeff_one_add_X_pow, one_pow, mul_one, mul_assoc, coeff_add, coeff_one, coeff_X_pow, coeff_natCast_mul, pp.one_lt.ne, show ∀ q : ℤ[X], (X * q).coeff 1 = q.coeff 0 from fun q => coeff_X_mul q 0] at k
  have k1 : c.coeff 0 = 1 := by simpa [pp.ne_zero] using k
  rw [← X_mul_divX_add c, k1] at e
  refine ⟨_, (aeval (⟨a, h⟩ : integralElementsSubring₂ na) c.divX).2, ?_⟩
  have := congrArg (fun q => (aeval (⟨a, h⟩ : integralElementsSubring₂ na) q).1) e
  simpa [add_comm (a * _)] using this
theorem abv_sub_eq_abv_pow_sub_one {n : ℕ} (n1 : v n = 1) (k : b ^ n = 1) (h : v (a - b) < 1) : v (a - b) = v (a ^ n - 1) := by
  have n0 : n ≠ 0 := by rintro rfl; simp at n1
  have b1 : v b = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) n0).1 (by rw [← v.map_pow, k, v.map_one])
  have b0 : b ≠ 0 := fun e => by simp [e] at b1
  have u : v (a / b - 1) = v (a - b) := by rw [div_sub_one b0, map_div₀, b1, div_one]
  have u1 : v (a / b) = 1 := (abv_eq_of_abv_sub_lt₂ na (by rwa [u, v.map_one])).trans v.map_one
  rw [← u, ← div_one (a ^ n), ← k, ← div_pow, k, ← geom_sum_mul, v.map_mul, abv_eq_of_abv_sub_lt₂ na (a := Finset.sum _ _) (b := n), n1, one_mul]
  have := abv_multiset_sum_induction na (R := (· < 1)) (g := fun i => (a / b) ^ i - 1 ^ i) one_pos (Finset.range n).1 (fun _ _ => lt_of_le_of_lt) fun i _ => (abv_pow_sub_pow_le_abv_sub na u1.le v.map_one.le i).trans_lt (u ▸ h)
  rw [n1]
  simpa [Finset.sum_eq_multiset_sum] using this
end
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (L : IntermediateField (Qb p) F) (ζ : Qb p)
def ndN (f : F) : Prop := ∃ g ∈ L, ∃ G ∈ L, ∃ η : Qb p, f = g ^ p * (1 + η ^ p • G) ∧ v G ≤ 1 ∧ (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ ResidueNotPthPower v L G)
def normalFormCondition (a : F) : Prop := ∀ b ∈ L, v (b - a) ≤ 1 → ndN v L ζ (1 + (ζ - 1) ^ p • b)
variable {v L ζ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (z : IsPrimitiveRoot ζ p) {a b y : F}
theorem hasNormalForm_pow_mul (h : y ∈ L) (k : ndN v L ζ a) : ndN v L ζ (y ^ p * a) :=
  let ⟨g, m, G, m', η, e, o⟩ := k; ⟨y * g, mul_mem h m, G, m', η, by rw [e, mul_pow, mul_assoc], o⟩
theorem hasNormalForm_one_add_smul (m : a ∈ L) (h : v a ≤ 1) : ndN v L ζ (1 + (ζ - 1) ^ p • a) := ⟨1, one_mem _, a, m, _, by simp, h, .inl rfl⟩
include vc in
theorem abv_smul_eq_norm_mul (c : Qb p) (a : F) : v (c • a) = ‖c‖ * v a := by rw [Algebra.smul_def, v.map_mul, vc]
include z in
theorem norm_sub_one_pos_and_lt_one : 0 < ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 := ⟨norm_pos_iff.2 (sub_ne_zero.2 (z.ne_one (Fact.out : p.Prime).one_lt)), AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime₂ (by simp [z.pow_eq_one])⟩
include na in
theorem normalFormCondition_of_abv_sub_le_one (h : normalFormCondition v L ζ a) (k : v (b - a) ≤ 1) : normalFormCondition v L ζ b := fun c m o => h c m (by simpa using abv_add_le_of_le_of_le na o k)
include na vc z
theorem hasNormalForm_one_add_smul_of_Rd {c : Qb p} (c1 : 1 < ‖c‖) (c2 : ‖ζ - 1‖ ^ p * ‖c‖ ≤ 1) (m : a ∈ L) (h : ResidueNotPthPower v L b) (k : v (a - c • b) < ‖c‖) : ndN v L ζ (1 + (ζ - 1) ^ p • a) := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c p0
  have c0 : d ^ p ≠ 0 := norm_pos_iff.1 (one_pos.trans c1)
  have e : v ((d ^ p)⁻¹ • a - b) < 1 := by
    rwa [← inv_smul_smul₀ c0 b, ← smul_sub, abv_smul_eq_norm_mul vc, norm_inv, inv_mul_lt_one₀ (one_pos.trans c1)]
  have u : v ((d ^ p)⁻¹ • a) ≤ 1 := by simpa using abv_add_le_of_le_of_le na e.le h.2.1
  rw [norm_pow] at c1 c2
  refine ⟨1, one_mem _, _, L.smul_mem m, (ζ - 1) * d, by rw [one_pow, one_mul, mul_pow, mul_smul, smul_inv_smul₀ c0], u, .inr ⟨?_, ?_, L.smul_mem m, u, fun β o => not_lt.1 fun l => (h.2.2 β o).not_gt ?_⟩⟩
  · rw [norm_mul]
    exact lt_mul_of_one_lt_right (norm_sub_one_pos_and_lt_one z).1 ((one_lt_pow_iff_of_nonneg (norm_nonneg _) p0.ne').1 c1)
  · rwa [← mul_pow, ← norm_mul, pow_le_one_iff_of_nonneg (norm_nonneg _) p0.ne'] at c2
  · simpa using abv_sub_lt_of_lt_of_lt na l e
theorem exists_smul_p_eq_pow_smul_abv_eq_one : ∃ κ : F, (ζ - 1) • (p : F) = (ζ - 1) ^ p • κ ∧ v κ = 1 ∧ v (κ + 1) ≤ ‖ζ - 1‖ := by
  obtain ⟨p0, p1⟩ := norm_sub_one_pos_and_lt_one z
  have l0 := pow_ne_zero p (norm_pos_iff.1 p0)
  obtain ⟨c, c1, e⟩ := exists_one_add_pow_prime_eq₂ na (Fact.out : p.Prime) ((vc _).trans_le p1.le)
  obtain ⟨κ, k⟩ : ∃ κ : F, (ζ - 1) • (p : F) = (ζ - 1) ^ p • κ := ⟨_, (smul_inv_smul₀ l0 _).symm⟩
  have c2 : v ((ζ - 1) • c) ≤ ‖ζ - 1‖ := by rw [abv_smul_eq_norm_mul vc]; exact mul_le_of_le_one_right p0.le c1
  have u : κ * (1 + (ζ - 1) • c) = -1 := smul_right_injective F l0 (by
    rw [← map_one (algebraMap (Qb p) F), ← map_add, ← map_pow, add_sub_cancel, z.pow_eq_one, map_one] at e
    simp only [Algebra.smul_def, map_pow] at k ⊢
    linear_combination -e - (1 + algebraMap (Qb p) F (ζ - 1) * c) * k)
  have k1 : v κ = 1 := by
    have := congrArg v u
    rwa [v.map_mul, abv_eq_of_abv_sub_lt₂ na (a := 1 + _) (b := 1) (by simpa using c2.trans_lt p1), v.map_neg, v.map_one, mul_one] at this
  exact ⟨κ, k, k1, by rwa [show κ + 1 = -(κ * (ζ - 1) • c) by linear_combination u, v.map_neg, v.map_mul, k1, one_mul]⟩
theorem exists_normalForm_division_step (m : a ∈ L) (m' : y ∈ L) (h : ‖ζ - 1‖ * v y < 1) : ∃ a' ∈ L, ∃ e, (ndN v L ζ (1 + (ζ - 1) ^ p • a') → ndN v L ζ (1 + (ζ - 1) ^ p • a)) ∧ v a' = v (a - y ^ p - e) ∧
    v (a' - (a - y ^ p - e)) ≤ ‖ζ - 1‖ ^ p * v (y ^ p + e) * v a' ∧ ‖ζ - 1‖ ^ p * v (y ^ p + e) < 1 ∧ v e ≤ v y ∧ v (e + y) ≤ ‖ζ - 1‖ * max (v y) (v y ^ 2) := by
  obtain ⟨κ, k, k1, k2⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
  rw [← abv_smul_eq_norm_mul vc] at h
  obtain ⟨c, c1, e⟩ := exists_one_add_pow_prime_eq₂ na (Fact.out : p.Prime) h.le
  have e' : (1 + (ζ - 1) • y) ^ p = 1 + (ζ - 1) ^ p • (y ^ p + κ * y * (1 + (ζ - 1) • y * c)) := by
    rw [e]
    simp only [Algebra.smul_def, map_pow, mul_pow] at k ⊢
    linear_combination y * (1 + algebraMap (Qb p) F (ζ - 1) * y * c) * k
  have u : v (1 + (ζ - 1) • y) = 1 := (abv_eq_of_abv_sub_lt₂ na (b := 1) (by simpa using h)).trans v.map_one
  have u0 : (1 + (ζ - 1) • y) ^ p ≠ 0 := pow_ne_zero _ fun o => by simp [o] at u
  have g : 1 + (ζ - 1) • y ∈ L := add_mem (one_mem _) (L.smul_mem m')
  have p0 := (norm_sub_one_pos_and_lt_one z).1
  have l0 := pow_ne_zero p (norm_pos_iff.1 p0)
  have lt := (abv_pow_sub_pow_le_abv_sub na u.le v.map_one.le p).trans_lt (by simpa using h)
  have a1 : v (κ * y * (1 + (ζ - 1) • y * c)) ≤ v y := by
    rw [v.map_mul, v.map_mul, k1, one_mul]
    exact mul_le_of_le_one_right (v.nonneg _) ((integralElementsSubring₂ na).add_mem (one_mem _) (mul_mem h.le c1))
  have a2 : v (κ * y * (1 + (ζ - 1) • y * c) + y) ≤ ‖ζ - 1‖ * max (v y) (v y ^ 2) := by
    rw [show κ * y * (1 + (ζ - 1) • y * c) + y = (κ + 1) * y + (ζ - 1) • (y ^ 2 * (κ * c)) by simp only [Algebra.smul_def]; ring]
    refine abv_add_le_of_le_of_le na ?_ ?_
    · rw [v.map_mul]; gcongr; exact le_max_left _ _
    · rw [abv_smul_eq_norm_mul vc, v.map_mul, v.map_mul, k1, one_mul, v.map_pow]; gcongr; exact (mul_le_of_le_one_right (sq_nonneg _) c1).trans (le_max_right _ _)
  generalize κ * y * (1 + (ζ - 1) • y * c) = E at *
  have mE : y ^ p + E ∈ L := by
    rw [← inv_smul_smul₀ l0 (_ + E), ← sub_eq_iff_eq_add'.2 e']
    exact L.smul_mem (sub_mem (pow_mem g _) (one_mem _))
  rw [e', one_pow, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow] at lt
  refine ⟨(a - y ^ p - E) / (1 + (ζ - 1) • y) ^ p, div_mem (sub_sub a _ _ ▸ sub_mem m mE) (pow_mem g _), E, fun o => ?_, by rw [map_div₀, v.map_pow, u, one_pow, div_one], le_of_eq ?_, lt, a1, a2⟩
  · convert hasNormalForm_pow_mul g o using 1
    rw [mul_add, mul_smul_comm, mul_div_cancel₀ _ u0, mul_one, e']
    module
  · rw [← norm_pow, ← abv_smul_eq_norm_mul vc, ← v.map_mul, ← v.map_neg, ← sub_eq_iff_eq_add'.2 e', sub_mul, mul_div_cancel₀ _ u0, one_mul, neg_sub]
variable {T : ℝ} (T1 : 1 < T) (T2 : ‖ζ - 1‖ * T ^ 2 ≤ 1)
include T1 T2
theorem normalFormCondition_of_sub_pow_add (h : v a ≤ T) (m : y ∈ L) (k : v y ^ p ≤ T) (g : normalFormCondition v L ζ (a - y ^ p + y)) : normalFormCondition v L ζ a := fun b mb o => by
  obtain ⟨p0, p1⟩ := norm_sub_one_pos_and_lt_one z
  have pp := (Fact.out : p.Prime).ne_zero
  have y1 : v y ≤ T := (le_total (v y) 1).elim (·.trans T1.le) fun l => (le_self_pow₀ l pp).trans k
  have y0 := v.nonneg y
  obtain ⟨a', m', e, f, a1, a2, -, a3, a4⟩ := exists_normalForm_division_step na vc z mb m (by nlinarith [mul_pos p0 (sub_pos.2 T1)])
  have b1 : v b ≤ T := by simpa using abv_add_le_of_le_of_le na (o.trans T1.le) h
  have t : v (y ^ p + e) ≤ T := abv_add_le_of_le_of_le na (v.map_pow _ _ ▸ k) (a3.trans y1)
  rw [sub_sub] at a1
  refine f (g a' m' ?_)
  convert abv_add_le_of_le_of_le na (abv_sub_le_of_le_of_le na (a2.trans ?_) (a4.trans ?_)) o using 2
  · ring
  · refine .trans ?_ T2
    rw [sq, mul_assoc]
    exact mul_le_mul (pow_le_of_le_one p0.le p1.le pp) (mul_le_mul t (a1.trans_le (abv_sub_le_of_le_of_le na b1 t)) (v.nonneg _) (by positivity)) (by positivity) p0.le
  · exact (mul_le_mul_of_nonneg_left (max_le (by nlinarith) (by nlinarith)) p0.le).trans T2
theorem normalFormCondition_add_algebraMap {c : Qb p} (h : v a ≤ T) (k : ‖c‖ ≤ T) (g : normalFormCondition v L ζ a) : normalFormCondition v L ζ (a + algebraMap _ F c) := by
  have pp : p.Prime := Fact.out
  obtain ⟨y, e⟩ := IsAlgClosed.exists_root (X ^ p - (X + C c)) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast pp.one_lt), degree_X_pow]; exact_mod_cast pp.ne_zero)
  replace e : y ^ p = y + c := by simpa [sub_eq_zero] using e
  refine normalFormCondition_of_sub_pow_add na vc z T1 T2 (abv_add_le_of_le_of_le na h ((vc c).trans_le k)) (L.algebraMap_mem y) ?_ (by rw [← map_pow, e]; simpa [add_sub_add_right_eq_sub] using g)
  rw [vc]
  refine (le_or_gt ‖y‖ 1).elim (fun l => (pow_le_one₀ (norm_nonneg _) l).trans T1.le) fun l => ?_
  have := IsUltrametricDist.norm_add_le_max y c
  rw [← e, norm_pow] at this
  exact ((le_max_iff.1 this).resolve_left (lt_self_pow₀ l pp.one_lt).not_ge).trans k
end ProPGrothendieck.CurveTowers.F
