import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
namespace V
open Finset MvPolynomial
section
variable {K : Type} [Field K] {p c : ℕ} {f : Cubic K} {ξ η ζ : ℕ → K} {x y z : ℤ → K}
theorem r0_per {a : ℤ → K} {q : ℕ} (h : ∀ i, a (i + q) = a i) (j : ℤ) : ∑ l ∈ range q, a (l + j) = ∑ l ∈ range q, a l := by
  have s : ∀ j : ℤ, ∑ l ∈ range q, a (l + (j + 1)) = ∑ l ∈ range q, a (l + j) := fun j => by
    have := (sum_range_succ' (fun l : ℕ => a (l + j)) q).symm.trans (sum_range_succ _ q)
    rw [add_comm (q : ℤ), h, Nat.cast_zero, zero_add, add_left_inj] at this
    exact (sum_congr rfl fun l _ => by push_cast; ring_nf).trans this
  induction j using Int.induction_on with
  | zero => simp
  | succ i o => rw [s, o]
  | pred i o => rw [← s, sub_add_cancel, o]
theorem r0_sh (h : TorsionTranslatesData p f ξ η ζ c x y z) (j : ℤ) : TorsionTranslatesData p f ξ η ζ c (fun l => x (j + l)) (fun l => y (j + l)) fun l => z (j + l) := by
  obtain ⟨a, b, d, e, t, h⟩ := h
  refine ⟨a, b, d, e, Eq.trans ?_ t, fun i => by simpa only [← add_assoc] using h (j + i)⟩
  simpa only [add_comm j, tr] using r0_per (q := p ^ 2) (fun i => by exact_mod_cast (h i).2.2.1) j
variable [CharP K p] (hp : p.Prime) (p2 : p ≠ 2) (h : TorsionTranslatesData p f ξ η ζ c x y z)
include hp p2 h
theorem r0_inv : ((2 * c : ℤ) ^ (p - 2) : ℤ) * (2 * c : K) = 1 := by
  have := Fact.mk hp
  have n : ((2 * c : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((CharP.cast_eq_zero_iff K p 2).1 o))) h.1
  have e : ((2 * c : ℕ) : K) ^ p = (2 * c : ℕ) := map_natCast (frobenius K p) _
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp.two_le
  rw [show p - 2 = m by omega]
  rw [show ((2 * c : ℕ) : K) ^ p = ((2 * c : ℕ) : K) ^ (m + 2) by rw [← hm]] at e
  push_cast at n e ⊢
  exact mul_right_cancel₀ n (by linear_combination e)
theorem r0_core {k : K} (hk : k * (2 * c) = 1) : k * (∑ l ∈ range (p ^ 2), z l * z l - ∑ l ∈ range (p ^ 2), (∑ m ∈ range p, z (l + m)) * ∑ m ∈ range p, z (l + m)) = ζ 1 ∧
    k * ∑ l ∈ range (p ^ 2), (z l - ζ 1) * (z l - ζ 1) * (z l - ζ 1) = ξ 1 ∧ k * c * ∑ l ∈ range (p ^ 2), (-1) ^ l * ((z l - ζ 1) * (z l - ζ 1)) = x 0 ∧ y 0 = (z 0 - ζ 1) * (x 0 - ξ 1) - η 1 ∧
    k * c * ((z 0 - ζ 1 + (z (-1) - ζ 1)) * (x 0 - ξ 1)) = η 1 ∧ -((z 0 - ζ 1) * (z (-1) - ζ 1) * (x 0 - ξ 1)) - x 0 * x 0 = f.c ∧ η 1 * η 1 - f.c * ξ 1 = f.d := by
  obtain ⟨-, hb, -, -, tz, h⟩ := h
  have p0 : (p : K) = 0 := CharP.cast_eq_zero K p
  have l1 : p < p ^ 2 := by nlinarith [hp.two_le]
  have od : Odd (p ^ 2) := (hp.odd_of_ne_two p2).pow
  have q0 : ∀ t : K, ∑ _l ∈ range (p ^ 2), t = 0 := fun t => by simp
  have H : ∀ (j : ℕ) i φ, 0 < j → j < p ^ 2 → φ = ∑ l ∈ range j, z (i + l) - ζ j → LiesOnCubicCurve f (ξ j) (η j) ∧ x i ≠ ξ j ∧ φ * (x i - ξ j) = y i + η j ∧ x (i + j) = φ ^ 2 - x i - ξ j - f.b ∧
      y (i + j) = -y i - φ * (x (i + j) - x i) := fun j i φ a b e => by
    obtain ⟨o, n, s, u⟩ := (h i).2.2.2.2 j _ a b rfl
    rw [s, add_sub_cancel_right] at e
    exact e ▸ ⟨o, n, div_mul_cancel₀ _ (sub_ne_zero.2 n), u⟩
  have H1 := fun i => H 1 i (z i - ζ 1) one_pos (hp.one_lt.trans l1) (by simp)
  rw [Nat.cast_one, hb] at H1
  have px : ∀ i, x (i + (p ^ 2 : ℕ)) = x i := fun i => by exact_mod_cast (h i).1
  have pz : ∀ i, z (i + (p ^ 2 : ℕ)) = z i := fun i => by exact_mod_cast (h i).2.2.1
  replace tz : ∑ l ∈ range (p ^ 2), z l = c := tz
  have D : ∀ i, (z (i + 1) - ζ 1 + (z i - ζ 1)) * (x (i + 1) - ξ 1) = 2 * η 1 := fun i => by linear_combination (H1 (i + 1)).2.2.1 + (H1 i).2.2.1 + (H1 i).2.2.2.2
  have e1 : ∑ l ∈ range (p ^ 2), z l * z l = ∑ l ∈ range (p ^ 2), (x (l + 1) + x l + 2 * ζ 1 * z l - ζ 1 ^ 2) := sum_congr rfl fun l _ => by linear_combination -(H1 l).2.2.2.1
  have e2 : ∑ l ∈ range (p ^ 2), (∑ m ∈ range p, z (l + m)) * ∑ m ∈ range p, z (l + m) = ∑ l ∈ range (p ^ 2), (x (l + p) + x l + 2 * ζ p * ∑ m ∈ range p, z (l + m) - (ζ p ^ 2 - ξ p - f.b)) :=
    sum_congr rfl fun l _ => by linear_combination -(H p l _ hp.pos l1 rfl).2.2.2.1
  have e3 : ∑ l ∈ range (p ^ 2), (z l - ζ 1) * (z l - ζ 1) * (z l - ζ 1) = ∑ l ∈ range (p ^ 2), (ξ 1 * (z (l + 1) + z l) + (z l - ζ 1) * x l - (z (l + 1) - ζ 1) * x (l + 1) + (2 * η 1 - 2 * ξ 1 * ζ 1)) :=
    sum_congr rfl fun l _ => by linear_combination D l - (z l - ζ 1) * (H1 l).2.2.2.1
  have e4 : ∑ l ∈ range (p ^ 2), (-1) ^ l * ((z l - ζ 1) * (z l - ζ 1)) = ∑ l ∈ range (p ^ 2), ((-1) ^ l * x l - (-1) ^ (l + 1) * x (l + 1 : ℕ)) :=
    sum_congr rfl fun l _ => by push_cast; linear_combination -(-1) ^ l * (H1 l).2.2.2.1
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, q0, r0_per px, ← mul_sum] at e1 e2
  rw [sum_comm, sum_congr rfl fun m _ => (r0_per pz _).trans tz, sum_const, card_range, nsmul_eq_mul, p0] at e2
  rw [sum_add_distrib, q0, sum_sub_distrib, r0_per (a := fun l => (z l - ζ 1) * x l) (fun i => by rw [px, pz]), sum_add_distrib, ← mul_sum, sum_add_distrib, r0_per pz, tz] at e3
  rw [sum_range_sub' (fun l : ℕ => (-1) ^ l * x l), od.neg_one_pow, ← zero_add ((p ^ 2 : ℕ) : ℤ), px, Nat.cast_zero] at e4
  have d0 := D (-1)
  rw [neg_add_cancel] at d0
  obtain ⟨⟨a1, -, o1⟩, n, s, -⟩ := H1 0
  have o2 := (h 0).2.2.2.1.2.2
  simp only [Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, a1, hb] at o1 o2
  refine ⟨by rw [e1, e2, tz]; linear_combination ζ 1 * hk, by rw [e3]; linear_combination ξ 1 * hk, by rw [e4]; linear_combination x 0 * hk, by linear_combination -s, by rw [d0]; linear_combination η 1 * hk,
    mul_left_cancel₀ (sub_ne_zero.2 n) ?_, by linear_combination o1⟩
  linear_combination o2 - o1 - (z 0 - ζ 1) * (x 0 - ξ 1) * d0 + ((z 0 - ζ 1) * (x 0 - ξ 1) + y 0 - η 1) * s
end
section
variable {I J K : Type} [Field K] {G H : MvPolynomial I ℤ} {a b n : ℕ} {A : Set K} {g : I → J → K} {d : ℝ}
theorem r0_mu (h : G ∈ restrictTotalDegree I ℤ a) (k : H ∈ restrictTotalDegree I ℤ b) (l : a + b ≤ n := by omega) : G * H ∈ restrictTotalDegree I ℤ n := by
  rw [mem_restrictTotalDegree] at *
  exact (totalDegree_mul G H).trans (by omega)
theorem mem_restrictTotalDegree_of_le (h : G ∈ restrictTotalDegree I ℤ a) (l : a ≤ n := by omega) : G ∈ restrictTotalDegree I ℤ n := by
  rw [mem_restrictTotalDegree] at *
  omega
theorem r0_X (i : I) : X i ∈ restrictTotalDegree I ℤ 1 := (mem_restrictTotalDegree _ _ _).2 (totalDegree_X i).le
theorem r0_1 : 1 ∈ restrictTotalDegree I ℤ 0 := (mem_restrictTotalDegree _ _ _).2 totalDegree_one.le
theorem smul_mem_of_restrictTotalDegree {t : K} (h : ∀ m : ℤ, t * m ∈ A) (k : G ∈ restrictTotalDegree I ℤ n) (l : n ≤ d := by norm_num) : IsPolynomialOfDegreeLE₂ A g d fun j => t * aeval (g · j) G := by
  refine ⟨C t * G.map (algebraMap ℤ K), fun m => by rw [coeff_C_mul, coeff_map]; exact h _, le_trans (Nat.cast_le.2 ((totalDegree_mul _ _).trans ?_)) l, fun j => by rw [map_mul, eval_C, eval_map]; rfl⟩
  rw [totalDegree_C, zero_add]
  exact (sup_mono (support_map_subset _ _)).trans ((mem_restrictTotalDegree _ _ _).1 k)
theorem r0_ad {u v : J → K} (hA : ∀ s ∈ A, ∀ t ∈ A, s + t ∈ A) (h : IsPolynomialOfDegreeLE₂ A g d u) (k : IsPolynomialOfDegreeLE₂ A g d v) : IsPolynomialOfDegreeLE₂ A g d fun j => u j + v j := by
  obtain ⟨G, a1, a2, a3⟩ := h
  obtain ⟨H, b1, b2, b3⟩ := k
  exact ⟨G + H, fun m => by (first | (unfold MvPolynomial.coeff at *; (rw [coeff_add])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_add])) | ((first | rewrite [coeff_add] | (unfold MvPolynomial.coeff; rewrite [coeff_add]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_add]) | (have hh_ := coeff_add; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_add; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_add] | simp only [coeff_add] | skip); (try with_reducible rfl))); exact hA _ (a1 m) _ (b1 m), (Nat.cast_le.2 (totalDegree_add G H)).trans (by rw [Nat.cast_max]; exact max_le a2 b2), fun j => by rw [map_add, ← a3, ← b3]⟩
theorem isPolynomialOfDegreeLE_bot_of_restrictTotalDegree (k : G ∈ restrictTotalDegree I ℤ n) (l : n ≤ d) {u : J → K} (e : ∀ j, aeval (g · j) G = u j) : IsPolynomialOfDegreeLE₂ (⊥ : Subring K) g d u := by
  simpa only [one_mul, e] using smul_mem_of_restrictTotalDegree (A := (⊥ : Subring K)) (g := g) (t := 1) (fun m => mul_mem (one_mem _) (intCast_mem _ m)) k l
end
theorem r0_pol (p c : ℕ) (hp : p.Prime) (p2 : p ≠ 2) : ∃ G : Fin 5 → MvPolynomial ℤ ℤ, (∀ i, G i ∈ restrictTotalDegree ℤ ℤ 16) ∧ ∀ (K : Type) [Field K] [CharP K p] f (ξ η ζ : ℕ → K) x y z, TorsionTranslatesData p f ξ η ζ c x y z →
    ∀ i, aeval z (G i) = ![ξ 1, η 1, f.c, f.d, ζ 1] i := by
  obtain ⟨k, hk⟩ : ∃ k, k = (2 * c : ℤ) ^ (p - 2) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : MvPolynomial ℤ ℤ, a = k • (∑ l ∈ range (p ^ 2), X (l : ℤ) * X (l : ℤ) - ∑ l ∈ range (p ^ 2), (∑ m ∈ range p, X (l + m : ℤ)) * ∑ m ∈ range p, X (l + m : ℤ)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k • ∑ l ∈ range (p ^ 2), (X (l : ℤ) - a) * (X (l : ℤ) - a) * (X (l : ℤ) - a) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (k * c) • ∑ l ∈ range (p ^ 2), (-1 : ℤ) ^ l • ((X (l : ℤ) - a) * (X (l : ℤ) - a)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (k * c) • ((X 0 - a + (X (-1) - a)) * (u - b)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -((X 0 - a) * (X (-1) - a) * (u - b)) - u * u := ⟨_, rfl⟩
  have a1 : a ∈ restrictTotalDegree ℤ ℤ 2 := ha ▸ Submodule.smul_mem _ _ (sub_mem (sum_mem fun _ _ => r0_mu (r0_X _) (r0_X _)) (sum_mem fun _ _ => r0_mu (sum_mem fun _ _ => r0_X _) (sum_mem fun _ _ => r0_X _)))
  have a2 : ∀ l, X l - a ∈ restrictTotalDegree ℤ ℤ 2 := fun l => sub_mem (mem_restrictTotalDegree_of_le (r0_X l)) a1
  have b1 : b ∈ restrictTotalDegree ℤ ℤ 6 := hb ▸ Submodule.smul_mem _ _ (sum_mem fun _ _ => r0_mu (r0_mu (n := 4) (a2 _) (a2 _)) (a2 _))
  have u1 : u ∈ restrictTotalDegree ℤ ℤ 4 := hu ▸ Submodule.smul_mem _ _ (sum_mem fun _ _ => Submodule.smul_mem _ _ (r0_mu (a2 _) (a2 _)))
  have u2 := sub_mem (mem_restrictTotalDegree_of_le (n := 6) u1) b1
  have e1 : e ∈ restrictTotalDegree ℤ ℤ 8 := he ▸ Submodule.smul_mem _ _ (r0_mu (add_mem (a2 _) (a2 _)) u2)
  have w1 : w ∈ restrictTotalDegree ℤ ℤ 10 := hw ▸ sub_mem (neg_mem (r0_mu (r0_mu (n := 4) (a2 _) (a2 _)) u2)) (r0_mu u1 u1)
  refine ⟨![b, e, w, e * e - w * b, a], fun i => ?_, fun K _ _ f ξ η ζ x y z h i => ?_⟩
  · fin_cases i
    exacts [mem_restrictTotalDegree_of_le b1, mem_restrictTotalDegree_of_le e1, mem_restrictTotalDegree_of_le w1, sub_mem (r0_mu e1 e1) (r0_mu w1 b1), mem_restrictTotalDegree_of_le a1]
  obtain ⟨c1, c2, c3, -, c4, c5, c6⟩ := r0_core hp p2 h (hk ▸ r0_inv hp p2 h : (k : K) * _ = 1)
  replace ha : aeval z a = ζ 1 := by simpa [ha] using c1
  replace hb : aeval z b = ξ 1 := by simpa [hb, ha] using c2
  replace hu : aeval z u = x 0 := by simpa [hu, ha] using c3
  replace he : aeval z e = η 1 := by simpa [he, ha, hb, hu] using c4
  replace hw : aeval z w = f.c := by simpa [hw, ha, hb, hu] using c5
  fin_cases i
  exacts [hb, he, hw, by simpa [he, hw, hb] using c6, ha]
theorem r0_uni (p c : ℕ) (hp : p.Prime) (p2 : p ≠ 2) : ∃ G : Fin 4 → MvPolynomial ℤ ℤ, ∀ (K : Type) [Field K] [CharP K p] f (ξ η ζ : ℕ → K) x y z, TorsionTranslatesData p f ξ η ζ c x y z →
    ∀ i, aeval z (G i) = ![ξ 1, η 1, f.c, f.d] i := by
  obtain ⟨G, -, h⟩ := r0_pol p c hp p2
  exact ⟨fun i => G i.castSucc, fun K _ _ f ξ η ζ x y z o i => (h K f ξ η ζ x y z o _).trans (by fin_cases i <;> rfl)⟩
theorem r0_holds : R0 := by
  intro p K _ _ f ξ η ζ c x y z hp p2 h
  obtain ⟨G, g1, g2⟩ := r0_pol p c hp p2
  have g := fun i => isPolynomialOfDegreeLE_bot_of_restrictTotalDegree (g := sh z) (d := 40) (g1 i) (by norm_num) fun j => g2 K f ξ η ζ _ _ _ (r0_sh h j) i
  refine ⟨by rintro _ (rfl | rfl | rfl | rfl | rfl); exacts [g 0, g 1, g 4, g 2, g 3], fun A hA => ?_⟩
  have ad : ∀ s ∈ A, ∀ t ∈ A, s + t ∈ A := hA ▸ fun s a t b => r0_ad (fun _ a _ b => add_mem a b) a b
  have mA : ∀ {H : MvPolynomial (Fin 3) ℤ}, H ∈ restrictTotalDegree _ ℤ 3 → ∀ m : ℤ, aeval ![ξ 1, η 1, ζ 1] H * m ∈ A := fun k m =>
    hA ▸ isPolynomialOfDegreeLE_bot_of_restrictTotalDegree (Submodule.smul_mem _ m k) (by norm_num) fun _ => by simp [mul_comm]
  have m0 := mA (mem_restrictTotalDegree_of_le r0_1)
  have m1 := fun i => mA (mem_restrictTotalDegree_of_le (r0_X i))
  have m2 := fun i => mA (r0_mu (r0_X 2) (r0_X i))
  have m3 := mA (r0_mu (r0_mu (n := 2) (r0_X 2) (r0_X 2)) (r0_X 2))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : K) * (2 * c) = 1 := ⟨_, r0_inv hp p2 h⟩
  have co := fun j => (r0_core hp p2 (r0_sh h j) hk).2.2
  obtain ⟨P, hP⟩ : ∃ P : (ℤ → MvPolynomial ℤ ℤ) → MvPolynomial ℤ ℤ, ∀ a, P a = (k * c) • ∑ l ∈ range (p ^ 2), (-1 : ℤ) ^ l • a l := ⟨_, fun _ => rfl⟩
  have dP : ∀ {a n}, (∀ l, a l ∈ restrictTotalDegree ℤ ℤ n) → P a ∈ restrictTotalDegree ℤ ℤ n := fun o => hP _ ▸ Submodule.smul_mem _ _ (sum_mem fun _ _ => Submodule.smul_mem _ _ (o _))
  have d0 := dP fun _ => r0_1
  have d1 := dP fun l => neg_mem (add_mem (r0_X l) (r0_X l))
  have d2 := dP fun l => r0_mu (n := 2) (r0_X l) (r0_X l)
  have ex : ∀ j, x j = aeval (sh z · j) (P fun l => X l * X l) + ζ 1 * aeval (sh z · j) (P fun l => -(X l + X l)) + ζ 1 * ζ 1 * aeval (sh z · j) (P fun _ => 1) := fun j => by
    have := (co j).1
    rw [add_zero] at this
    rw [← this]
    simp only [hP, map_intCast, map_sum, map_mul, map_neg, map_add, map_one, aeval_X, sh, zsmul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by push_cast; ring
  have x0 := r0_X (0 : ℤ)
  constructor
  · convert r0_ad (g := sh z) (d := 2) ad (r0_ad ad (smul_mem_of_restrictTotalDegree m0 d2) (smul_mem_of_restrictTotalDegree (m1 2) d1)) (smul_mem_of_restrictTotalDegree (m2 2) d0) using 2 with j
    simp [ex j]
  · convert r0_ad (g := sh z) (d := 3) ad (r0_ad ad (r0_ad ad (smul_mem_of_restrictTotalDegree m0 (r0_mu (n := 3) x0 d2)) (smul_mem_of_restrictTotalDegree (m1 2) (sub_mem (r0_mu x0 d1) d2))) (r0_ad ad (smul_mem_of_restrictTotalDegree (m2 2) (sub_mem (r0_mu x0 d0) d1)) (smul_mem_of_restrictTotalDegree m3 (neg_mem d0))))
      (r0_ad ad (r0_ad ad (smul_mem_of_restrictTotalDegree (m1 0) (neg_mem x0)) (smul_mem_of_restrictTotalDegree (m2 0) r0_1)) (smul_mem_of_restrictTotalDegree (m1 1) (neg_mem r0_1))) using 2 with j
    have := (co j).2.1
    simp only [add_zero] at this
    rw [this, ex j]
    simp only [map_mul, map_sub, map_neg, map_one, aeval_X, Matrix.cons_val, show sh z 0 j = z j from congrArg z (add_zero j)]
    ring
end V
theorem r0_holds : ProPGrothendieck.CurveTowers.U.V.R0 := V.r0_holds
end ProPGrothendieck.CurveTowers.U
