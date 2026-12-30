import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part07
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Finset ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} {s : Set.Icc (0 : ℝ) 1}
def mp_E (v : AbsoluteValue F ℝ) (s : Set.Icc (0 : ℝ) 1) (a b : F) : Prop := v a ≤ 1 ∧ v (a - b) ≤ s
theorem absoluteValue_mul_le_of_le_one {a b : F} {r : ℝ} (ha : v a ≤ 1) (hb : v b ≤ r) : v (a * b) ≤ r := by
  rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) ha).trans hb
theorem mp_refl {a : F} (ha : v a ≤ 1) : mp_E v s a a := ⟨ha, by simpa using s.2.1⟩
variable (h : IsNonarchimedean v)
include h
theorem mp_right {a b : F} (e : mp_E v s a b) : v b ≤ 1 := by
  have := abv_sub_le_of_le h e.1 (e.2.trans s.2.2); rwa [sub_sub_cancel] at this
theorem mp_symm {a b : F} (e : mp_E v s a b) : mp_E v s b a := ⟨mp_right h e, by rw [v.map_sub]; exact e.2⟩
theorem mp_trans {a b c : F} (e : mp_E v s a b) (e' : mp_E v s b c) : mp_E v s a c :=
  ⟨e.1, by have := abv_add_le_of_le h e.2 e'.2; rwa [sub_add_sub_cancel] at this⟩
theorem mp_add {a b c d : F} (e : mp_E v s a b) (e' : mp_E v s c d) : mp_E v s (a + c) (b + d) :=
  ⟨abv_add_le_of_le h e.1 e'.1, by rw [add_sub_add_comm]; exact abv_add_le_of_le h e.2 e'.2⟩
theorem mp_mul {a b c d : F} (e : mp_E v s a b) (e' : mp_E v s c d) : mp_E v s (a * c) (b * d) :=
  ⟨abv_mul_le_one e.1 e'.1, by
    rw [show a * c - b * d = a * (c - d) + d * (a - b) by ring]
    exact abv_add_le_of_le h (absoluteValue_mul_le_of_le_one e.1 e'.2) (absoluteValue_mul_le_of_le_one (mp_right h e') e.2)⟩
theorem mp_small {a b : F} (ha : v a ≤ 1) (hb : v b ≤ s) : mp_E v s (a + b) a :=
  ⟨abv_add_le_of_le h ha (hb.trans s.2.2), by rwa [add_sub_cancel_left]⟩
theorem mp_sum {ι : Type} (S : Finset ι) (f g : ι → F) (e : ∀ i ∈ S, mp_E v s (f i) (g i)) :
    mp_E v s (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact mp_refl (by simp)
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact mp_add h (e a (mem_insert_self _ _)) (ih fun i hi => e i (mem_insert_of_mem hi))
theorem mp_prod {ι : Type} (S : Finset ι) (f g : ι → F) (e : ∀ i ∈ S, mp_E v s (f i) (g i)) :
    mp_E v s (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact mp_refl (by simp)
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mp_mul h (e a (mem_insert_self _ _)) (ih fun i hi => e i (mem_insert_of_mem hi))
theorem mp_pow {a b : F} (e : mp_E v s a b) (n : ℕ) : mp_E v s (a ^ n) (b ^ n) := by
  simpa using mp_prod h (range n) (fun _ => a) (fun _ => b) fun _ _ => e
omit h in
theorem mp_inv {a b : F} (e : mp_E v s a b) (ha : v a = 1) (hb : v b = 1) : mp_E v s a⁻¹ b⁻¹ := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  refine ⟨by rw [map_inv₀, ha, inv_one], ?_⟩
  rw [inv_sub_inv a0 b0, map_div₀, map_mul, ha, hb, mul_one, div_one, v.map_sub]; exact e.2
theorem mp_fin {p : ℕ} {κ X Y A B C : F} {δ R : ℝ} (d1 : δ ≤ 1) (e : mp_E v s (X ^ p) Y) (hX : v X ≤ 1) (k1 : v κ ≤ 1) (hA : v A ≤ δ) (hB : v B ≤ δ) (hC : v C ≤ δ)
    (hκ : v κ ^ p ≤ δ ∨ v Y = 1) (h1 : v (B + κ ^ p * Y + C) ≤ R) : v ((A + κ * X) ^ p - (B + κ ^ p * Y + C)) ≤ max δ (R * s) := by
  have d0 := (v.nonneg _).trans hA
  have e1 := (mp_pow h (mp_small (s := ⟨δ, d0, d1⟩) h (abv_mul_le_one k1 hX) hA) p).2
  have k : v κ ^ p ≤ max δ R := hκ.elim le_max_of_le_left fun y1 => by
    have := abv_sub_le_of_le h (abv_sub_le_of_le h (le_max_of_le_right h1) (le_max_of_le_left hC)) (le_max_of_le_left hB)
    rwa [show B + κ ^ p * Y + C - C - B = κ ^ p * Y by ring, map_mul, y1, mul_one, map_pow] at this
  have e2 : v (κ ^ p * (X ^ p - Y)) ≤ max δ (R * s) := by
    rw [map_mul, map_pow]
    refine (mul_le_mul k e.2 (v.nonneg _) (le_max_of_le_left d0)).trans ?_
    rw [max_mul_of_nonneg _ _ s.2.1]
    exact max_le_max_right _ (mul_le_of_le_one_right d0 s.2.2)
  rw [show (A + κ * X) ^ p - (B + κ ^ p * Y + C) = (κ * X + A) ^ p - (κ * X) ^ p - (B + C) + κ ^ p * (X ^ p - Y) by rw [add_comm A, mul_pow]; ring]
  exact abv_add_le_of_le h (le_max_of_le_left (abv_sub_le_of_le h e1 (abv_add_le_of_le h hB hC))) e2
variable {p : ℕ} (hp : p.Prime) (hv : v (p : F) ≤ s)
include hp hv
theorem mp_frob {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : mp_E v s ((a + b) ^ p) (a ^ p + b ^ p) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨a, ha⟩ : abvIntegerSubring₂ h) ⟨b, hb⟩
  have e : (a + b) ^ p = a ^ p + b ^ p + a * b * r * p := by
    have := congrArg Subtype.val hr
    push_cast at this; rw [this]; ring
  rw [e]
  exact mp_small h (abv_add_le_of_le h (abv_pow_le_one ha _) (abv_pow_le_one hb _)) (absoluteValue_mul_le_of_le_one (abv_mul_le_one (abv_mul_le_one ha hb) r.2) hv)
theorem mp_frob_sum {ι : Type} (S : Finset ι) (f : ι → F) (e : ∀ i ∈ S, v (f i) ≤ 1) :
    mp_E v s ((∑ i ∈ S, f i) ^ p) (∑ i ∈ S, f i ^ p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [hp.ne_zero] using mp_refl (v := v) (s := s) (a := 0) (by simp)
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have e' := fun i hi => e i (mem_insert_of_mem hi)
    have ea := e a (mem_insert_self _ _)
    exact mp_trans h (mp_frob h hp hv ea (abv_sum_le_of_forall_le₂ h S f zero_le_one e')) (mp_add h (mp_refl (abv_pow_le_one ea _)) (ih e'))
theorem mp_frob_nat (n : ℕ) : mp_E v s ((n : F) ^ p) n := by
  simpa using mp_frob_sum h hp hv (range n) (fun _ => (1 : F)) (by simp)
end
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
  {L : IntermediateField (Qb p) F} {s : Set.Icc (0 : ℝ) 1} (h : IsNonarchimedean v)
include h
theorem mp_core (hv : v (p : F) ≤ s) {G z H N : F} {δ : ℝ} (hG : IsSmoothWithCoordinate v D L G) (z0 : D z ≠ 0) (hz : v z ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ s)
    (e1 : v (z ^ p - G) ≤ δ) (e2 : v (D G) = δ * v (D z)) (b : Fin p → L) (hH : H = ∑ i, (b i).1 * z ^ i.1)
    (hb : ∀ i, v (b i) ≤ 1) (hN : N ∈ L) (e3 : mp_E v s N (H ^ p)) : mp_E v s ((D H / D z) ^ p) (D N / D G) := by
  obtain ⟨⟨Gm, G1, -⟩, -, -, G0, hD⟩ := hG
  have zG : ∀ k : ℕ, mp_E v s ((z ^ k) ^ p) (G ^ k) := fun k => by
    rw [pow_right_comm]; exact mp_pow h ⟨abv_pow_le_one hz _, e1.trans d1⟩ k
  have bG : ∀ i, v (D (b i) / D G) ≤ 1 := fun i => (abv_div_le_of_le_mul (v.nonneg _) (hD _ (b i).2).2).trans (hb i)
  have bz : ∀ i, v (D (b i) / D z) ≤ s := fun i => by
    rw [show D (b i) / D z = D (b i) / D G * (D G / D z) by field_simp]
    exact absoluteValue_mul_le_of_le_one (bG i) ((abv_div_le_of_le_mul d0 e2.le).trans d1)
  have n1 : ∀ k : ℕ, v (k : F) ≤ 1 := fun k => (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one h)
  have t1 : ∀ i : Fin p, v ((b i).1 * (i.1 * z ^ (i.1 - 1))) ≤ 1 := fun i => abv_mul_le_one (hb i) (abv_mul_le_one (n1 _) (abv_pow_le_one hz _))
  have a1 : mp_E v s (D H / D z) (∑ i, (b i).1 * (i.1 * z ^ (i.1 - 1))) := by
    rw [hH, map_sum, sum_div]
    refine mp_sum h _ _ _ fun i _ => ?_
    rw [show D ((b i).1 * z ^ i.1) / D z = (b i).1 * (i.1 * z ^ (i.1 - 1)) + z ^ i.1 * (D (b i) / D z) by
      rw [D.leibniz, D.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp]
    exact mp_small h (t1 i) (absoluteValue_mul_le_of_le_one (abv_pow_le_one hz _) (bz i))
  have a2 : mp_E v s ((D H / D z) ^ p) (∑ i, (b i).1 ^ p * (i.1 * G ^ (i.1 - 1))) := by
    refine mp_trans h (mp_trans h (mp_pow h a1 p) (mp_frob_sum h hp.out hv _ _ fun i _ => t1 i)) (mp_sum h _ _ _ fun i _ => ?_)
    rw [mul_pow, mul_pow]
    exact mp_mul h (mp_refl (abv_pow_le_one (hb i) _)) (mp_mul h (mp_frob_nat h hp.out hv _) (zG _))
  have a3 : mp_E v s N (∑ i, (b i).1 ^ p * G ^ i.1) := by
    refine mp_trans h e3 ?_
    rw [hH]
    refine mp_trans h (mp_frob_sum h hp.out hv _ _ fun i _ => abv_mul_le_one (hb i) (abv_pow_le_one hz _)) (mp_sum h _ _ _ fun i _ => ?_)
    rw [mul_pow]; exact mp_mul h (mp_refl (abv_pow_le_one (hb i) _)) (zG _)
  have a4 : mp_E v s (D (∑ i, (b i).1 ^ p * G ^ i.1) / D G) (∑ i, (b i).1 ^ p * (i.1 * G ^ (i.1 - 1))) := by
    rw [map_sum, sum_div]
    refine mp_sum h _ _ _ fun i _ => ?_
    rw [show D ((b i).1 ^ p * G ^ i.1) / D G = (b i).1 ^ p * (i.1 * G ^ (i.1 - 1)) + G ^ i.1 * (b i).1 ^ (p - 1) * (D (b i) / D G) * p by
      rw [D.leibniz, D.leibniz_pow, D.leibniz_pow]; simp only [smul_eq_mul, nsmul_eq_mul]; field_simp]
    exact mp_small h (abv_mul_le_one (abv_pow_le_one (hb i) _) (abv_mul_le_one (n1 _) (abv_pow_le_one G1 _)))
      (absoluteValue_mul_le_of_le_one (abv_mul_le_one (abv_mul_le_one (abv_pow_le_one G1 _) (abv_pow_le_one (hb i) _)) (bG i)) hv)
  have mL : ∑ i, (b i).1 ^ p * G ^ i.1 ∈ L := sum_mem fun i _ => mul_mem (pow_mem (b i).2 _) (pow_mem Gm _)
  refine mp_trans h a2 (mp_trans h (mp_symm h a4) ⟨a4.1, ?_⟩)
  rw [← sub_div, ← map_sub]
  exact (abv_div_le_of_le_mul (v.nonneg _) (hD _ (sub_mem mL hN)).2).trans (mp_symm h a3).2
end
theorem mp_re {n : ℕ} (n2 : 2 ≤ n) {P t l R : ℝ} (P1 : 1 < P) (t0 : 0 < t) (l0 : 0 < l) (e : l ^ n * P = 1) (a : t ^ (n + 1) ≤ R) (b : l ^ 20 ≤ R ^ 20 * P) :
    (t ^ n) ^ (n + 1) * max ((l / t) ^ n) (R * (l / t)) ≤ (Real.exp (-(Real.log P / (20 * (n + 1) ^ 2))) * R) ^ (n + 1) := by
  have R0 : 0 < R := (pow_pos t0 _).trans_le a
  obtain ⟨x, rfl⟩ : ∃ x, Real.exp x = t := ⟨_, Real.exp_log t0⟩
  obtain ⟨y, rfl⟩ : ∃ x, Real.exp x = R := ⟨_, Real.exp_log R0⟩
  obtain ⟨m, rfl⟩ : ∃ x, Real.exp x = l := ⟨_, Real.exp_log l0⟩
  obtain ⟨L, rfl⟩ : ∃ x, Real.exp x = P := ⟨_, Real.exp_log (by linarith)⟩
  rw [mul_max_of_nonneg _ _ (by positivity), Real.log_exp]
  simp only [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub, max_le_iff, Real.exp_le_exp, Real.exp_eq_one_iff, Real.one_lt_exp_iff] at *
  push_cast at *
  have N : (2 : ℝ) ≤ n := by exact_mod_cast n2
  generalize (n : ℝ) = N' at *
  obtain ⟨k, hk, e'⟩ : ∃ k, k = L / (20 * (N' + 1) ^ 2) ∧ 20 * (N' + 1) ^ 2 * k = L := ⟨_, rfl, mul_div_cancel₀ _ (by positivity)⟩
  rw [← hk]
  have m0 : m ≤ 0 := by nlinarith
  have m2 : -L ≤ 2 * m := by nlinarith
  constructor <;> refine le_of_mul_le_mul_left ?_ (show 0 < N' + 1 by positivity)
  · have u := mul_le_mul_of_nonneg_left a (sq_nonneg N')
    have w := mul_le_mul_of_nonneg_left b (show 0 ≤ 2 * N' + 1 by positivity)
    have z := mul_le_mul_of_nonneg_left N P1.le
    have e2 := congrArg (N' * ·) e
    nlinarith
  · have u := mul_le_mul_of_nonneg_left a (show 0 ≤ (N' + 1) * N' - 1 by nlinarith)
    nlinarith
end ProPGrothendieck.CurveTowers.T.K
