import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open WittVector Finset

variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O]

variable (p O) in
structure RootSystem where
  ζ : ℕ → O
  pow_eq (n : ℕ) : ζ (n + 1) ^ p = ζ n
  isPrimitiveRoot (n : ℕ) : IsPrimitiveRoot (ζ n) (p ^ n)

namespace Fontaine

theorem associated_pow [IsDomain O] {n : ℕ} {ζ : O} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    Associated (((ζ - 1) ^ (p - 1)) ^ p ^ n) (p : O) := by
  rw [← Polynomial.eval_one_cyclotomic_prime_pow (p := p) n, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h,
    Polynomial.eval_prod, ← pow_mul', ← Nat.totient_prime_pow_succ hp.out, ← h.card_primitiveRoots, ← prod_const]
  refine .prod _ _ _ fun ξ hξ => ?_
  obtain ⟨i, -, hi, rfl⟩ := h.isPrimitiveRoot_iff.1 (isPrimitiveRoot_of_mem_primitiveRoots hξ)
  simpa using (h.associated_sub_one_pow_sub_one_of_coprime hi).neg_right

variable [Fact ¬IsUnit (p : O)]

def flat (x : ℕ → O) (hx : ∀ n, x (n + 1) ^ p = x n) : Perfection (ModP O p) p :=
  ⟨fun n => Ideal.Quotient.mk _ (x n), fun n => by rw [← map_pow, hx]⟩

@[simp] theorem coeff_flat (x : ℕ → O) (hx : ∀ n, x (n + 1) ^ p = x n) (n : ℕ) :
    Perfection.coeff _ p n (flat x hx) = Ideal.Quotient.mk _ (x n) := rfl

def theta (n : ℕ) : WittVector p (Perfection (ModP O p) p) →+* O ⧸ Ideal.span {(p : O)} ^ (n + 1) :=
  (ghostComponentModPPow n).comp (map (Perfection.coeff _ p n))

theorem theta_teichmuller {n : ℕ} {x : Perfection (ModP O p) p} {y : O}
    (h : Ideal.Quotient.mk _ y = Perfection.coeff _ p n x) :
    theta n (teichmuller p x) = Ideal.Quotient.mk _ (y ^ p ^ n) := by
  simpa [theta, h] using ghostComponentModPPow_map_mk n (teichmuller p y)

@[simp] theorem theta_flat (x : ℕ → O) (hx : ∀ n, x (n + 1) ^ p = x n) (n : ℕ) :
    theta n (teichmuller p (flat x hx)) = Ideal.Quotient.mk _ (x 0) :=
  (theta_teichmuller (y := x n) rfl).trans (congrArg _ (Perfection.coeffMonoidHom_pow_p_pow_self ⟨x, hx⟩ n))

def lift (γ : O →+* O) : WittVector p (Perfection (ModP O p) p) →+* WittVector p (Perfection (ModP O p) p) :=
  map (Perfection.map p (Ideal.quotientMap _ γ (by simp [Ideal.span_le])))

theorem lift_flat {γ : O →+* O} {x : ℕ → O} (hx : ∀ n, x (n + 1) ^ p = x n) (h : ∀ n, γ (x n) = x n) :
    lift γ (teichmuller p (flat x hx)) = teichmuller p (flat x hx) :=
  (map_teichmuller ..).trans (congrArg _ (Perfection.ext fun n => by simp [h]))

theorem theta_lift (γ : O →+* O) {n : ℕ} {x : WittVector p (Perfection (ModP O p) p)} {u : O}
    (h : theta n x = Ideal.Quotient.mk _ u) : theta n (lift γ x) = Ideal.Quotient.mk _ (γ u) := by
  obtain ⟨y, hy⟩ := map_surjective _ Ideal.Quotient.mk_surjective (map (Perfection.coeff _ p n) x)
  have : map (Perfection.coeff _ p n) (lift γ x) = map (Ideal.Quotient.mk _) (map γ y) := by
    ext i
    have := congrArg (·.coeff i) hy
    simp only [map_coeff] at this
    simp [lift, ← this]
  simp only [theta, RingHom.comp_apply, ← hy, this, ghostComponentModPPow_map_mk, Ideal.Quotient.eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  simpa [ghostComponent_apply, aeval_wittPolynomial] using map_dvd γ h

theorem prime_dvd_iff {x : WittVector p (Perfection (ModP O p) p)} : ↑p ∣ x ↔ constantCoeff x = 0 :=
  Ideal.mem_span_singleton.symm.trans (mem_span_p_iff_coeff_zero_eq_zero x)

variable [IsDomain O] [CharZero O] {ξ : WittVector p (Perfection (ModP O p) p)} {π : ℕ → O}
  (hξ : ∀ n, Perfection.coeff _ p n (constantCoeff ξ) = Ideal.Quotient.mk _ (π n))
  (hπ : ∀ n, Associated (π n ^ p ^ n) (p : O))
include hξ hπ

theorem pow_eq_zero_of_mul_eq_zero {n : ℕ} {z : ModP O p}
    (h : Perfection.coeff _ p (n + 1) (constantCoeff ξ) * z = 0) : z ^ p = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [hξ, ← map_mul, Ideal.Quotient.eq_zero_iff_dvd] at h
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd, ← mul_dvd_mul_iff_left (NeZero.ne (p : O))]
  calc (p * p : O) ∣ p ^ p := sq (p : O) ▸ pow_dvd_pow _ hp.out.two_le
    _ ∣ π (n + 1) ^ p * z ^ p := mul_pow _ z p ▸ pow_dvd_pow_of_dvd h p
    _ ∣ _ := mul_dvd_mul_right ((pow_dvd_pow _ (Nat.le_self_pow n.succ_ne_zero p)).trans (hπ _).dvd) _

theorem pow_dvd_of_dvd_mul (m : ℕ) {y : WittVector p (Perfection (ModP O p) p)} 
    (h : (p : WittVector p _) ^ m ∣ ξ * y) : (p : WittVector p _) ^ m ∣ y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    have := prime_dvd_iff.1 ((dvd_pow_self _ m.succ_ne_zero).trans h)
    obtain ⟨y, rfl⟩ := (prime_dvd_iff (x := y)).2 <| Perfection.ext fun n => by
      rw [← Perfection.coeff_pow_p']
      exact pow_eq_zero_of_mul_eq_zero hξ hπ (n := n) (by rw [← map_mul, ← map_mul, this, map_zero])
    obtain ⟨z, hz⟩ := h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨z, sub_eq_zero.1 (eq_zero_of_p_mul_eq_zero _ (by linear_combination hz))⟩)

variable (hO : ∀ (n : ℕ) (a b : O), a ^ p ^ n ∣ b ^ p ^ n → a ∣ b)
include hO

theorem dvd_of_coeff_eq_zero {x : Perfection (ModP O p) p} (hx : Perfection.coeff _ p 0 x = 0) :
    constantCoeff ξ ∣ x := by
  have (n : ℕ) : Perfection.coeff _ p n (constantCoeff ξ) ∣ Perfection.coeff _ p n x := by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n x)
    rw [hξ, ← hz]
    refine map_dvd _ (hO n _ _ ((hπ n).dvd.trans ?_))
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_pow, hz]
    exact (Perfection.coeffMonoidHom_pow_p_pow_self x n).trans hx
  choose y hy using this
  have key (n) : Perfection.coeff _ p n x = Perfection.coeff _ p n (constantCoeff ξ) * y (n + 1) ^ p := by
    rw [← Perfection.coeff_pow_p', hy, mul_pow, Perfection.coeff_pow_p']
  refine ⟨⟨fun n => y (n + 1) ^ p, fun n => ?_⟩, Perfection.ext key⟩
  rw [← sub_eq_zero, ← sub_pow_char]
  exact pow_eq_zero_of_mul_eq_zero hξ hπ (n := n) (by rw [mul_sub, ← key, hy, sub_self])

theorem exists_eq_of_theta_eq_zero {n : ℕ} (h : theta n ξ = 0) {x : WittVector p (Perfection (ModP O p) p)}
    (hx : theta n x = 0) : ∀ m ≤ n + 1, ∃ a b, x = ξ * a + p ^ m * b := by
  intro m hm
  induction m with
  | zero => exact ⟨0, x, by simp⟩
  | succ m ih =>
    obtain ⟨a, b, rfl⟩ := ih (by omega)
    obtain ⟨c, hc⟩ := (prime_dvd_iff (x := b - teichmuller p (constantCoeff b))).2 (by rw [map_sub]; simp)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n (constantCoeff b))
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (theta n c)
    have : (p : O) ^ (n + 1) ∣ p ^ m * (p * z + y ^ p ^ n) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem, ← hx,
        eq_add_of_sub_eq hc]
      simp only [map_add, map_mul, map_pow, map_natCast, theta_teichmuller hy, hz, h, zero_mul, zero_add]
    replace := (pow_dvd_pow _ hm).trans this
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (NeZero.ne _)), dvd_add_right (dvd_mul_right ..),
      ← Ideal.Quotient.eq_zero_iff_dvd, map_pow, hy] at this
    obtain ⟨d, hd⟩ := dvd_of_coeff_eq_zero hξ hπ hO
      ((Perfection.coeffMonoidHom_pow_p_pow_self (constantCoeff b) n).symm.trans this)
    obtain ⟨c, hc⟩ := (prime_dvd_iff (x := b - ξ * teichmuller p d)).2 (by rw [map_sub, map_mul, hd]; simp)
    exact ⟨a + p ^ m * teichmuller p d, c, by linear_combination (p : WittVector p _) ^ m * hc⟩

end Fontaine

open Fontaine in
theorem exists_coboundary_of_sum_eq_zero [IsDomain O] [CharZero O] (unit : ¬IsUnit (p : O))
    (root : ∀ x : O, ∃ y, y ^ p = x) (hO : ∀ (n : ℕ) (a b : O), a ^ p ^ n ∣ b ^ p ^ n → a ∣ b)
    (R : RootSystem p O) {ι : Type} [Fintype ι] (n : ℕ) (c : ι → ℤ) (y : ι → O)
    (h : ∑ i, c i * y i ^ p ^ (n + 1) = 0) :
    ∃ u : O, ∀ (γ : O →+* O) (m : ι → ℕ), (∀ j, γ (R.ζ j) = R.ζ j) → (∀ i, γ (y i) = R.ζ (n + 1) ^ m i * y i) →
      (p : O) ^ (n + 1) ∣ γ u - u - (R.ζ 1 - 1) * ∑ i, c i * (m i * y i ^ p ^ (n + 1)) := by
  have := Fact.mk unit
  choose r hr using root
  let e (j) := teichmuller p (flat (fun i => R.ζ (j + i)) fun i => R.pow_eq (j + i))
  have θe (j) : theta n (e j) = Ideal.Quotient.mk _ (R.ζ j) := theta_flat ..
  have pow (j) : e j ^ p ^ j = e 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_mul, ← ih, ← map_pow]
      congr 2
      exact Perfection.ext fun i => by rw [map_pow, coeff_flat, ← map_pow, add_right_comm, R.pow_eq, coeff_flat]
  let ξ := ∑ i ∈ range p, e 1 ^ i
  have θξ : theta n ξ = 0 := by
    simpa [ξ, θe] using congrArg (Ideal.Quotient.mk (Ideal.span {(p : O)} ^ (n + 1)))
      ((R.isPrimitiveRoot 1).geom_sum_eq_zero (by simpa using hp.out.one_lt))
  have hξ (j) : Perfection.coeff _ p j (constantCoeff ξ) = Ideal.Quotient.mk _ ((R.ζ (j + 1) - 1) ^ (p - 1)) := by
    have := congrArg (Polynomial.eval (Ideal.Quotient.mk _ (R.ζ (j + 1))))
      (Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd (ModP O p) hp.out.not_dvd_one)
    simp only [ξ, map_sum, map_pow]
    simpa [Polynomial.cyclotomic_prime, e, add_comm] using this
  have hπ (j) := associated_pow (R.isPrimitiveRoot (j + 1))
  have ker {x} (hx) := exists_eq_of_theta_eq_zero (x := x) hξ hπ hO θξ hx _ le_rfl
  let a i := teichmuller p (flat (fun j => r^[j] (y i)) fun j => by rw [Function.iterate_succ_apply', hr])
  have θa (i) : theta n (a i) = Ideal.Quotient.mk _ (y i) := theta_flat ..
  clear_value a
  obtain ⟨U, b, hU⟩ := ker (x := ∑ i, c i * a i ^ p ^ (n + 1)) (by
    simpa [θa] using congrArg (Ideal.Quotient.mk (Ideal.span {(p : O)} ^ (n + 1))) h)
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (theta n U)
  refine ⟨u, fun γ m hζ hm => ?_⟩
  have γξ : lift γ ξ = ξ := by simp only [ξ, map_sum, map_pow, e, lift_flat _ fun i => hζ (1 + i)]
  have he : e (n + 1) ^ p ^ (n + 1) = 1 + ξ * (e 1 - 1) := by rw [geom_sum_mul, pow, ← pow 1, pow_one]; ring
  clear_value ξ e
  let f := Ideal.Quotient.mk (Ideal.span {ξ ^ 2, (p : WittVector p _) ^ (n + 1)})
  have fξ : f ξ ^ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inl rfl))
  have fp : f p ^ (n + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr rfl))
  rw [map_natCast] at fp
  have taylor (x z) (j : ℕ) : (x + f ξ * z) ^ j = x ^ j + j * x ^ (j - 1) * f ξ * z := by
    obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub (f ξ * z) x j
    linear_combination hw + z ^ 2 * w * fξ
  have key (i) : f (lift γ (a i)) ^ p ^ (n + 1) = (1 + m i * f ξ * (f (e 1) - 1)) * f (a i) ^ p ^ (n + 1) := by
    obtain ⟨z, b, hz⟩ := ker (x := lift γ (a i) - e (n + 1) ^ m i * a i) (by simp [theta_lift γ (θa i), hm, θa, θe])
    have he := congrArg f he
    simp only [eq_add_of_sub_eq' hz, map_add, map_mul, map_pow, map_natCast, fp, zero_mul, add_zero, taylor,
      Nat.cast_pow, map_sub, map_one] at he ⊢
    rw [mul_pow, pow_right_comm, he, taylor, one_pow, one_pow, mul_one]
  let x := lift γ U - U - (e 1 - 1) * ∑ i, c i * (m i * a i ^ p ^ (n + 1))
  have : f (ξ * x) = 0 := by
    have h₁ := congrArg f hU
    have h₂ := congrArg (fun x => f (lift γ x)) hU
    simp only [x, map_add, map_mul, map_pow, map_natCast, map_intCast, map_sum, map_sub, map_one, fp, zero_mul,
      add_zero, γξ, key] at h₁ h₂ ⊢
    rw [mul_sub, mul_sub, ← h₁, ← h₂, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_eq_zero fun i _ => by ring
  obtain ⟨z, b, hz⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
  have := map_dvd (theta n) (pow_dvd_of_dvd_mul hξ hπ (n + 1) (y := x - z * ξ) ⟨b, by linear_combination -hz⟩)
  rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk _), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)] at this
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem]
  simpa [x, θξ, θe, θa, theta_lift γ hu.symm, hu] using this

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
