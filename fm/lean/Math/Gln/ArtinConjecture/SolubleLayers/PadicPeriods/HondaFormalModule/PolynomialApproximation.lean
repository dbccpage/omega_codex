import Mathlib
namespace ArtinSoluble.P.Honda
open MvPolynomial
variable {p q : ℕ} {A A' : Type} [CommRing A] [CommRing A'] {U V : A}

def ell (p q : ℕ) : ℕ → A → A
  | 0, U => U
  | n + 1, U => p ^ (n + 1) * U + ell p q n (U ^ q)

theorem ell_succ (n : ℕ) (U : A) : ell p q (n + 1) U = p * ell p q n U + U ^ q ^ (n + 1) := by
  induction n generalizing U with
  | zero => simp [ell]
  | succ n ih => rw [ell, ih (U ^ q), ell]; ring

theorem map_ell {F : Type} [FunLike F A A'] [RingHomClass F A A'] (φ : F) (n : ℕ) (U : A) : φ (ell p q n U) = ell p q n (φ U) := by
  induction n generalizing U <;> simp [ell, *]

theorem ell_mul (h : V ^ q = V) (n : ℕ) (U : A) : ell p q n (V * U) = V * ell p q n U := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih => rw [ell, ell, mul_pow, h, ih]; ring

theorem sub_dvd_ell (n : ℕ) : U - V ∣ ell p q n U - ell p q n V := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_ell, map_ell, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self (U - V))]

theorem dvd_pow_sub (hq : p ∣ q) (h : (p : A) ∣ U - V) : p * (U - V) ∣ U ^ q - V ^ q := by
  rw [← geom_sum₂_mul]
  exact mul_dvd_mul_right ((dvd_geom_sum₂_iff_of_dvd_sub h).2 ((Nat.cast_dvd_cast hq).mul_right _)) _

theorem dvd_ell (hq : p ∣ q) (n : ℕ) (h : (p : A) ∣ U - V) : p ^ n * (U - V) ∣ ell p q n U - ell p q n V := by
  induction n generalizing U V with
  | zero => simp [ell]
  | succ n ih =>
    obtain ⟨a, ha⟩ := dvd_pow_sub hq h
    obtain ⟨b, hb⟩ := ih (dvd_of_mul_right_dvd (dvd_pow_sub hq h))
    exact ⟨1 + a * b, by rw [ell, ell]; linear_combination hb + p ^ n * b * ha⟩

theorem ell_lin (hq : 2 ≤ q) {I : Ideal A} (hU : U ∈ I) (hV : V ∈ I) {k : ℕ} (h : U - V ∈ I ^ k) :
    ∀ n, ell p q n U - ell p q n V - p ^ n * (U - V) ∈ I ^ (k + 1)
  | 0 => by simp [ell]
  | n + 1 => by
    have : U ^ q - V ^ q ∈ I ^ (k + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
      rw [pow_succ I]
      convert add_mem (Ideal.mul_mem_mul (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow U V (m + 1)) h) hU)
        (Ideal.mul_mem_mul h (I.mul_mem_left (V ^ m) hV)) using 1; ring
    convert Ideal.mem_of_dvd _ (sub_dvd_ell (p := p) (q := q) n) this using 1
    rw [ell, ell]; ring

variable [hp : Fact p.Prime] {R σ : Type} [CommRing R] [IsDomain R] {f : ℕ}

theorem X_mem (i : σ) : X i ∈ idealOfVars σ R := Ideal.subset_span ⟨i, rfl⟩

theorem aeval_mem [Algebra R A] {J : Ideal A} {v : σ → A} (h : ∀ i, v i ∈ J) {n : ℕ} {U : MvPolynomial σ R}
    (hU : U ∈ idealOfVars σ R ^ n) : aeval v U ∈ J ^ n :=
  Ideal.le_comap_pow (aeval v) n (Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 (by simpa))) n hU)

variable (p f R) in
structure Base : Prop where
  two_le : 2 ≤ f
  ne : (p : R) ≠ 0
  fermat : ∀ r : R, (p : R) ∣ r ^ p ^ f - r

namespace Base
variable (h : Base p R f)
include h
theorem dvd : p ∣ p ^ f := dvd_pow_self _ (by have := h.two_le; omega)
theorem two_le_q : 2 ≤ p ^ f := hp.1.two_le.trans (Nat.le_of_dvd (pow_pos hp.1.pos _) h.dvd)

theorem support (U : MvPolynomial σ R) : ((p : MvPolynomial σ R) * U).support = U.support := by
  ext d; rw [mem_support_iff, ← map_natCast C, coeff_C_mul]; simp [h.ne]

theorem sat {U : MvPolynomial σ R} {k : ℕ} (n : ℕ) (e : (p : MvPolynomial σ R) ^ n * U ∈ idealOfVars σ R ^ k) : U ∈ idealOfVars σ R ^ k := by
  induction n with
  | zero => simpa using e
  | succ n ih => exact ih (by rwa [pow_succ', mul_assoc, mem_pow_idealOfVars_iff, h.support, ← mem_pow_idealOfVars_iff] at e)

theorem sat_xy {U : MvPolynomial (Fin 2) R} (s : ℕ) (e : (X 0 * X 1) ^ s ∣ p * U) : (X 0 * X 1) ^ s ∣ U := by
  obtain ⟨d, hd⟩ : ∃ d, (X 0 * X 1 : MvPolynomial (Fin 2) R) ^ s = monomial d 1 := ⟨_, by rw [X, X, monomial_mul, monomial_pow, mul_one, one_pow]⟩
  have key (U : MvPolynomial (Fin 2) R) := mem_ideal_span_monomial_image (x := U) (s := {d})
  simp only [Set.image_singleton, Ideal.mem_span_singleton, ← hd] at key
  rwa [key, h.support, ← key] at e

theorem frob (U : MvPolynomial σ R) : (p : MvPolynomial σ R) ∣ U ^ p ^ f - expand (p ^ f) U := by
  induction U using MvPolynomial.induction_on with
  | C r => simpa using map_dvd (C (σ := σ)) (h.fermat r)
  | add U V hU hV =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.1 U V f
    obtain ⟨a, ha⟩ := hU.add hV
    exact ⟨a + U * V * r, by rw [map_add]; linear_combination ha + hr⟩
  | mul_X U i hU => rw [map_mul, expand_X, mul_pow, ← sub_mul]; exact hU.mul_right _

theorem close {U V c W : MvPolynomial σ R} (hU : U ∈ idealOfVars σ R) (hV : V ∈ idealOfVars σ R) (hc : (p : MvPolynomial σ R) ∣ c) {n k : ℕ}
    (e : ell p (p ^ f) n U - ell p (p ^ f) n V - p ^ n * c * W ∈ idealOfVars σ R ^ (k + 1)) :
    ∃ W, U - (V + c * W) ∈ idealOfVars σ R ^ (k + 1) := by
  induction k with
  | zero => exact ⟨0, by simpa using sub_mem hU hV⟩
  | succ k ih =>
    obtain ⟨W', h1⟩ := ih (Ideal.pow_le_pow_right (by omega) e)
    have h2 := ell_lin (p := p) h.two_le_q hU (by simpa using sub_mem hU (Ideal.pow_le_self k.succ_ne_zero h1)) h1 n
    obtain ⟨b, hb⟩ := dvd_ell (U := V + c * W') (V := V) h.dvd n (by simpa using hc.mul_right W')
    refine ⟨W' + W - W' * b, h.sat n ?_⟩
    convert sub_mem e h2 using 1; linear_combination -hb
end Base

variable (p f) in
noncomputable def defect (a : R) (n : ℕ) (U : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  ell p (p ^ f) n U - (C a * ell p (p ^ f) n (X 0) + ell p (p ^ f) n (X 1))

variable (p f) in
noncomputable def pol (a : R) : ℕ → MvPolynomial (Fin 2) R
  | 0 => C a * X 0 + X 1
  | n + 1 => C a * X 0 + X 1 - Classical.epsilon fun G : MvPolynomial (Fin 2) R =>
      ell p (p ^ f) n (pol a n ^ p ^ f) - ell p (p ^ f) n (expand (p ^ f) (pol a n)) = p ^ (n + 1) * G ∧
      ∃ δ, pol a n ^ p ^ f - expand (p ^ f) (pol a n) = p * δ ∧ δ ∣ G

namespace Base
variable (h : Base p R f) (a : R)
include h
local notation "𝐈" => idealOfVars (Fin 2) R

theorem pol_succ (n : ℕ) : ∃ G, pol p f a (n + 1) = C a * X 0 + X 1 - G ∧
    ell p (p ^ f) n (pol p f a n ^ p ^ f) - ell p (p ^ f) n (expand (p ^ f) (pol p f a n)) = p ^ (n + 1) * G ∧
      ∃ δ, pol p f a n ^ p ^ f - expand (p ^ f) (pol p f a n) = p * δ ∧ δ ∣ G := by
  rw [pol]
  generalize pol p f a n = U
  obtain ⟨δ, hδ⟩ := h.frob U
  obtain ⟨b, hb⟩ := dvd_ell h.dvd n (h.frob U)
  exact ⟨_, rfl, Classical.epsilon_spec (p := fun G => ell p (p ^ f) n (U ^ p ^ f) - ell p (p ^ f) n (expand (p ^ f) U) = p ^ (n + 1) * G ∧
      ∃ δ, U ^ p ^ f - expand (p ^ f) U = p * δ ∧ δ ∣ G) ⟨δ * b, by rw [hb, hδ]; ring, δ, hδ, b, rfl⟩⟩

omit h in
theorem defect_succ {U} (hU : U ∈ 𝐈) (n : ℕ) : defect p f a (n + 1) U - p * defect p f a n U ∈ 𝐈 ^ (p ^ f) ^ (n + 1) := by
  convert sub_mem (Ideal.pow_mem_pow hU ((p ^ f) ^ (n + 1))) (add_mem (Ideal.mul_mem_left _ (C a) (Ideal.pow_mem_pow (X_mem 0) _))
    (Ideal.pow_mem_pow (X_mem 1) _)) using 1
  simp only [defect, ell_succ]; ring

theorem step {n : ℕ} (h1 : pol p f a n ∈ 𝐈) (h2 : defect p f a n (pol p f a n) ∈ 𝐈 ^ (n + 2)) :
    pol p f a (n + 1) - pol p f a n ∈ 𝐈 ^ (n + 2) ∧ pol p f a (n + 1) ∈ 𝐈 ∧ defect p f a (n + 1) (pol p f a (n + 1)) ∈ 𝐈 ^ (n + 3) := by
  obtain ⟨G, e1, e2, -⟩ := h.pol_succ a n
  generalize pol p f a (n + 1) = V, pol p f a n = U at *
  have e : p ^ (n + 1) * (V - U) = expand (p ^ f) (defect p f a n U) - defect p f a (n + 1) U := by
    simp only [defect, map_sub, map_add, map_mul, map_ell, expand_X, expand_C, ell, e1]; linear_combination e2
  have h3 : expand (p ^ f) (defect p f a n U) ∈ 𝐈 ^ (n + 3) := by
    have := aeval_mem (J := 𝐈 ^ p ^ f) (fun i => Ideal.pow_mem_pow (X_mem i) _) h2
    rw [← pow_mul] at this
    exact Ideal.pow_le_pow_right (by nlinarith [h.two_le_q]) this
  have h4 : defect p f a (n + 1) U ∈ 𝐈 ^ (n + 2) := (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ h2)).1
    (Ideal.pow_le_pow_right (Nat.lt_pow_self h.two_le_q) (defect_succ a h1 n))
  have h5 : V - U ∈ 𝐈 ^ (n + 2) := h.sat (n + 1) (e ▸ sub_mem (Ideal.pow_le_pow_right (by omega) h3) h4)
  have h6 : V ∈ 𝐈 := (Submodule.sub_mem_iff_left _ h1).1 (Ideal.pow_le_self (by omega) h5)
  refine ⟨h5, h6, ?_⟩
  convert add_mem h3 (ell_lin (p := p) h.two_le_q h6 h1 h5 (n + 1)) using 1
  rw [e]; simp only [defect]; ring

theorem pol_spec : ∀ n, pol p f a n ∈ 𝐈 ∧ defect p f a n (pol p f a n) ∈ 𝐈 ^ (n + 2)
  | 0 => ⟨add_mem (Ideal.mul_mem_left _ _ (X_mem 0)) (X_mem 1), by simp [defect, ell, pol]⟩
  | n + 1 => (h.step a (pol_spec n).1 (pol_spec n).2).2

theorem pol_sub (n : ℕ) : pol p f a (n + 1) - pol p f a n ∈ 𝐈 ^ (n + 2) := (h.step a (h.pol_spec a n).1 (h.pol_spec a n).2).1

theorem defect_mem {m n : ℕ} (h1 : m ≤ n) (h2 : (p ^ f) ^ m ≤ n) : defect p f a m (pol p f a n) ∈ 𝐈 ^ (p ^ f) ^ m := by
  obtain ⟨hU, e⟩ := h.pol_spec a n
  replace e := Ideal.pow_le_pow_right (h2.trans (n.le_add_right 2)) e
  generalize pol p f a n = U at *
  clear h2
  induction n, h1 using Nat.le_induction with
  | base => exact e
  | succ n hn ih =>
    refine ih (h.sat 1 ?_)
    simpa using sub_mem e (Ideal.pow_le_pow_right (Nat.pow_le_pow_right (pow_pos hp.1.pos f) (hn.trans n.le_succ)) (defect_succ (p := p) a hU n))

theorem honda_law_eq_add_mod (n : ℕ) : (∃ W, pol p f (1 : R) n = X 0 + X 1 + X 0 * X 1 * W) ∧
    ∃ V W : MvPolynomial (Fin 2) R, pol p f (1 : R) n = X 0 + X 1 + (p : MvPolynomial (Fin 2) R) * V + (X 0 * X 1) ^ p ^ (f - 1) * W := by
  induction n with
  | zero => exact ⟨⟨0, by simp [pol]⟩, 0, 0, by simp [pol]⟩
  | succ n ih =>
    obtain ⟨W, hW⟩ := ih.1
    obtain ⟨G, e, -, δ, hδ, b, rfl⟩ := h.pol_succ 1 n
    simp only [hW, map_add, map_mul, expand_X] at hδ
    generalize expand (p ^ f) W = W' at hδ
    have hs := fun U => h.sat_xy (U := U)
    rw [e, map_one]
    generalize (X 0 : MvPolynomial (Fin 2) R) = x, (X 1 : MvPolynomial (Fin 2) R) = y at hδ hs ⊢
    have key (x y W : MvPolynomial (Fin 2) R) (k : ℕ) : x * y ∣ (x + y + x * y * W) ^ p ^ k - (x ^ p ^ k + y ^ p ^ k + x ^ p ^ k * y ^ p ^ k * W') := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.1 x y k
      obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (x + y + x * y * W) (x + y) (p ^ k)
      obtain ⟨t, ht⟩ := dvd_pow_self (x * y) (pow_ne_zero k hp.1.ne_zero)
      exact ⟨W * s + p * r - t * W', by linear_combination hs + hr - W' * ht⟩
    constructor
    · obtain ⟨c, hc⟩ := @hs δ 1 (by rw [pow_one, ← hδ]; exact key ..)
      exact ⟨-c * b, by rw [hc]; ring⟩
    · obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.1 x y (f - 1)
      obtain ⟨r', hr'⟩ := exists_add_pow_prime_pow_eq hp.1 (x + y) (x * y * W) (f - 1)
      rw [show p ^ f = p ^ (f - 1) * p by rw [← pow_succ]; congr 1; have := h.two_le; omega] at hδ
      generalize p ^ (f - 1) = s at *
      obtain ⟨u, hu⟩ := dvd_sub_pow_of_dvd_sub (p := p) (a := (x + y + x * y * W) ^ s) (b := x ^ s + y ^ s + x ^ s * y ^ s * W ^ s)
        ⟨x * y * r + (x + y) * (x * y * W) * r', by linear_combination hr + hr'⟩ 1
      obtain ⟨v, hv⟩ := key (x ^ s) (y ^ s) (W ^ s) 1
      simp only [pow_one, ← pow_mul] at hu hv
      obtain ⟨c, hc⟩ := @hs (δ - p * u) s ⟨v, by linear_combination hu + hv - hδ⟩
      exact ⟨-u * b, -c * b, by linear_combination -b * hc⟩
end Base
end ArtinSoluble.P.Honda
