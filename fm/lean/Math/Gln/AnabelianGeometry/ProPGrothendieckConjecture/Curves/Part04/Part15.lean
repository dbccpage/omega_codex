import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open IntermediateField Polynomial
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
include hv
theorem st_le {a b : F} {r : ℝ} (x : v a ≤ r) (y : v b ≤ r) : v (a + b) ≤ r := (hv a b).trans (max_le x y)
theorem st_lt {a b : F} {r : ℝ} (x : v a < r) (y : v b < r) : v (a + b) < r := (hv a b).trans_lt (max_lt x y)
theorem st_tr {a b c : F} (x : v (a - b) < 1) (y : v (b - c) < 1) : v (a - c) < 1 := sub_add_sub_cancel a b c ▸ st_lt hv x y
theorem st_of_sub {a b : F} (x : v (a - b) < 1) (y : v a ≤ 1) : v b ≤ 1 := by
  rw [v.map_sub] at x
  exact sub_add_cancel b a ▸ st_le hv x.le y
theorem st_sum {I : Type} (s : Finset I) (f : I → F) {r : ℝ} (r0 : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) : v (∑ i ∈ s, f i) ≤ r :=
  Finset.sum_induction f (v · ≤ r) (fun _ _ => st_le hv) (v.map_zero ▸ r0) h
theorem abv_sum_sub_sum_lt_one {I : Type} (s : Finset I) (f g : I → F) (h : ∀ i ∈ s, v (f i - g i) < 1) : v (∑ i ∈ s, f i - ∑ i ∈ s, g i) < 1 :=
  Finset.sum_sub_distrib f g ▸ Finset.sum_induction _ (v · < 1) (fun _ _ => st_lt hv) (v.map_zero ▸ one_pos) h
omit hv in
theorem st_mul {a b : F} {r : ℝ} (x : v a ≤ 1) (y : v b ≤ r) : v (a * b) ≤ r := (v.map_mul a b).trans_le ((mul_le_of_le_one_left (v.nonneg b) x).trans y)
omit hv in
theorem st_p1 {a : F} (x : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 := (v.map_pow a n).trans_le (pow_le_one₀ (v.nonneg a) x)
def st_O : Subring F where
  carrier := {a | v a ≤ 1}
  mul_mem' := st_mul
  one_mem' := v.map_one.le
  add_mem' := st_le hv
  zero_mem' := v.map_zero.trans_le zero_le_one
  neg_mem' := (v.map_neg _).trans_le
theorem st_nat (n : ℕ) : v n ≤ 1 := natCast_mem (st_O hv) n
theorem st_pow {a b : F} (x : v a ≤ 1) (y : v b ≤ 1) (n : ℕ) : v (a ^ n - b ^ n) ≤ v (a - b) := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) by ring]
    exact st_le hv (st_mul x i) (st_mul (st_p1 y n) le_rfl)
variable {p : ℕ} [Fact p.Prime]
theorem st_bin {a b : F} (x : v a ≤ 1) (y : v b ≤ 1) : v ((a + b) ^ p - (a ^ p + b ^ p)) ≤ v p * v b := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (⟨a, x⟩ : st_O hv) ⟨b, y⟩
  have e' : (a + b) ^ p = a ^ p + b ^ p + p * a * b * r := congrArg Subtype.val e
  rw [e', show a ^ p + b ^ p + p * a * b * r - (a ^ p + b ^ p) = a * r * (p * b) by ring, ← v.map_mul]
  exact st_mul (st_mul x r.2) le_rfl
theorem st_frob (h : v p < 1) {I : Type} (s : Finset I) (f : I → F) (x : ∀ i, v (f i) ≤ 1) : v ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert j s n i =>
    have y := st_sum hv s f zero_le_one fun i _ => x i
    rw [Finset.sum_insert n, Finset.sum_insert n]
    exact st_tr hv (((st_bin hv (x j) y).trans (mul_le_of_le_one_right (v.nonneg _) y)).trans_lt h) (by rwa [add_sub_add_left_eq_sub])
theorem st_key (h : v p < 1) {G z : F} (x : v z ≤ 1) (e : v (z ^ p - G) < 1) (b : Fin p → F) (y : ∀ i, v (b i) ≤ 1) : v ((∑ i, b i * z ^ i.1) ^ p - ∑ i, G ^ i.1 * b i ^ p) < 1 :=
  st_tr hv (st_frob hv h _ _ fun i => st_mul (y i) (st_p1 x _)) (abv_sum_sub_sum_lt_one hv _ _ _ fun i _ => by
    rw [show (b i * z ^ i.1) ^ p - G ^ i.1 * b i ^ p = b i ^ p * ((z ^ p) ^ i.1 - G ^ i.1) by ring]
    exact (st_mul (st_p1 (y i) p) (st_pow hv (st_p1 x p) (st_of_sub hv e (st_p1 x p)) _)).trans_lt e)
theorem abv_primitiveRoot_eq_one_and_abv_prime_le {ζ : F} (h : IsPrimitiveRoot ζ p) : v ζ = 1 ∧ v p ≤ v (ζ - 1) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have a : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) hp.ne_zero).1 (by rw [← v.map_pow, h.pow_eq_one, v.map_one])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
  refine ⟨a, ?_⟩
  rw [Nat.cast_succ, ← h.prod_one_sub_pow_eq_order, map_prod, Nat.add_sub_cancel]
  refine (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun k _ => ?_).trans_eq ((Finset.prod_const _).trans (by rw [Finset.card_range]))
  rw [v.map_sub ζ]
  simpa using st_pow hv v.map_one.le a.le (k + 1)
end
variable {p : ℕ} [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F]
theorem st_span {z : F} (α β : K) (e : (z + algebraMap K F α) ^ p = algebraMap K F β) {a : F} (h : a ∈ K⟮z⟯) : ∃ b : Fin p → K, a = ∑ i, algebraMap K F (b i) * z ^ i.1 := by
  have hp : p.Prime := Fact.out
  have d : ((X + C α) ^ p - C β).natDegree = p := by rw [natDegree_sub_C, natDegree_pow, natDegree_X_add_C, mul_one]
  have m : ((X + C α) ^ p - C β).Monic := ((monic_X_add_C α).pow p).sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]; exact hp.pos)))
  have r : aeval z ((X + C α) ^ p - C β) = 0 := by simp [e]
  have : a ∈ K⟮z⟯.toSubalgebra := h
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ⟨_, m.ne_zero, r⟩, Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨f, rfl⟩ := this
  refine ⟨fun i => (f %ₘ ((X + C α) ^ p - C β)).coeff i, ?_⟩
  have l := (natDegree_modByMonic_lt f m (fun o => hp.ne_zero (by rw [← d, o, natDegree_one]))).trans_eq d
  refine (aeval_modByMonic_eq_self_of_root (p := f) r).symm.trans ((aeval_eq_sum_range' l z).trans ?_)
  rw [Finset.sum_range]
  simp only [Algebra.smul_def]
theorem st_trace {ζ : K} (h : IsPrimitiveRoot ζ p) {y : F} (σ : F ≃ₐ[K] F) (e : σ y = ζ • y) (j : ℕ) (l : j < p) : ∑ i ∈ Finset.range p, (σ ^ i) ((y - 1) ^ j) = (-1) ^ j * p := by
  have hp : p.Prime := Fact.out
  have a : ∀ i, (σ ^ i) y = ζ ^ i • y := fun i => by
    induction i with
    | zero => simp
    | succ i s => rw [pow_succ', AlgEquiv.mul_apply, s, map_smul, e, smul_smul, pow_succ]
  have b : ∀ j k, 0 < k → k + j < p → ∑ i ∈ Finset.range p, (σ ^ i) (y ^ k * (y - 1) ^ j) = 0 := fun j => by
    induction j with
    | zero =>
      intro k k0 l
      simp only [pow_zero, mul_one, map_pow, a, _root_.smul_pow, ← Finset.sum_smul, pow_right_comm ζ _ k]
      rw [(h.pow_of_coprime k (Nat.coprime_of_lt_prime k0.ne' l hp).symm).geom_sum_eq_zero hp.one_lt, zero_smul]
    | succ j s =>
      intro k k0 l
      simp only [show y ^ k * (y - 1) ^ (j + 1) = y ^ (k + 1) * (y - 1) ^ j - y ^ k * (y - 1) ^ j by ring, map_sub (σ ^ _) (_ * _), Finset.sum_sub_distrib]
      rw [s _ k.succ_pos (by omega), s k k0 (by omega), sub_zero]
  induction j with
  | zero => simp
  | succ j s =>
    simp only [show (y - 1) ^ (j + 1) = y ^ 1 * (y - 1) ^ j - (y - 1) ^ j by ring, map_sub (σ ^ _) (_ * _), Finset.sum_sub_distrib]
    rw [b j 1 one_pos (by omega), s (by omega)]
    ring
end ProPGrothendieck.CurveTowers.F
