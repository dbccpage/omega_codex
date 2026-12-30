import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Kronecker.PositivePoint
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.K
open Finset
theorem mean {ι : Type*} (s : Finset ι) (a w : ι → ℂ) (hw : ∀ i ∈ s, ‖w i‖ = 1) (inj : Set.InjOn w s) (d : ℝ)
    (h : ∀ j : ℕ, ‖∑ i ∈ s, a i * w i ^ (j + 1)‖ ≤ d) {k : ι} (hk : k ∈ s) : ‖a k‖ ≤ d := by
  have w0 : w k ≠ 0 := fun e => by simpa [e] using hw k hk
  let u : ι → ℂ := fun i => w i / w k
  have u1 : ∀ i ∈ s, ‖u i‖ = 1 := fun i hi => by simp [u, hw i hi, hw k hk]
  have key : ∀ J : ℕ, J * ‖a k‖ ≤ J * d + ∑ i ∈ s.erase k, ‖a i‖ * (2 / ‖u i - 1‖) := fun J => by
    have e : (J : ℂ) * a k = ∑ j ∈ range J, (∑ i ∈ s, a i * w i ^ (j + 1)) / w k ^ (j + 1)
        - ∑ i ∈ s.erase k, a i * (u i * ∑ j ∈ range J, u i ^ j) := by
      simp only [sum_div, mul_div_assoc, ← div_pow]
      rw [sum_comm, ← add_sum_erase s _ hk, div_self w0]
      simp only [mul_sum, u, pow_succ', one_pow, mul_one, sum_const, card_range, nsmul_eq_mul, add_sub_cancel_right]
    have : ‖(J : ℂ) * a k‖ = J * ‖a k‖ := by simp
    rw [← this, e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ((norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)))
    · refine (sum_le_card_nsmul _ _ d fun j _ => ?_).trans (by simp)
      simpa [hw k hk] using h j
    · obtain ⟨ik, hi⟩ := mem_erase.1 hi
      have : u i ≠ 1 := fun e => ik (inj hi hk ((div_eq_one_iff_eq w0).1 e))
      rw [geom_sum_eq this, norm_mul, norm_mul, u1 i hi, one_mul, norm_div]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, u1 i hi]; norm_num
  by_contra! c
  obtain ⟨J, hJ⟩ := exists_nat_gt ((∑ i ∈ s.erase k, ‖a i‖ * (2 / ‖u i - 1‖)) / (‖a k‖ - d))
  rw [div_lt_iff₀ (sub_pos.2 c)] at hJ
  have := key J
  linarith
theorem geo {Ω ι κ : Type*} [CommRing Ω] [IsDomain Ω] (s : Finset ι) (t : Finset κ) (a x : ι → Ω) (b y : κ → Ω)
    (h : ∀ j : ℕ, ∑ i ∈ s, a i * x i ^ j = ∑ k ∈ t, b k * y k ^ j) (γ : Ω) :
    ∑ i ∈ s with x i = γ, a i = ∑ k ∈ t with y k = γ, b k := by
  have p : ∀ Q : Polynomial Ω, ∑ i ∈ s, a i * Q.eval (x i) = ∑ k ∈ t, b k * Q.eval (y k) := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [Polynomial.eval_add, mul_add, sum_add_distrib, p, q]
    | monomial j c => simp only [Polynomial.eval_monomial, mul_left_comm _ c, ← mul_sum, h]
  let V := (s.image x ∪ t.image y).erase γ
  let q : Ω → Ω := fun z => ∏ v ∈ V, (z - v)
  have q0 : q γ ≠ 0 := prod_ne_zero_iff.2 fun v hv => sub_ne_zero.2 (mem_erase.1 hv).1.symm
  have q1 : ∀ z ∈ s.image x ∪ t.image y, ∀ c, c * q z = (if z = γ then c else 0) * q γ := fun z hz c => by
    split_ifs with e
    · rw [e]
    · rw [show q z = 0 from prod_eq_zero (mem_erase.2 ⟨e, hz⟩) (sub_self _), mul_zero, zero_mul]
  have := p (∏ v ∈ V, (Polynomial.X - Polynomial.C v))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
  refine mul_right_cancel₀ q0 ?_
  rw [sum_filter, sum_filter, sum_mul, sum_mul, ← sum_congr rfl fun i hi => q1 _ (mem_union_left _ (mem_image_of_mem x hi)) _,
    ← sum_congr rfl fun i hi => q1 _ (mem_union_right _ (mem_image_of_mem y hi)) _]
  exact this
theorem add_frob {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) {x y u v : R} (a : (p : R) ∣ x ^ p - u) (b : (p : R) ∣ y ^ p - v) :
    (p : R) ∣ (x + y) ^ p - (u + v) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp x y
  have : (x + y) ^ p - (u + v) = x ^ p - u + (y ^ p - v) + p * (x * y * r) := by rw [hr]; ring
  rw [this]; exact (a.add b).add (dvd_mul_right _ _)
theorem sum_frob {R ι : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (s : Finset ι) (x : ι → R) :
    (p : R) ∣ (∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p := by
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | insert i s hi h => rw [sum_insert hi, sum_insert hi]; exact add_frob hp (by simp) h
variable {G : Type*} [AddCommMonoid G]
theorem frob {p : ℕ} (hp : p.Prime) (f : AddMonoidAlgebra ℤ G) :
    (p : AddMonoidAlgebra ℤ G) ∣ f ^ p - AddMonoidAlgebra.mapDomain (p • ·) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [hp.ne_zero]
  | add f g a b => rw [AddMonoidAlgebra.mapDomain_add]; exact add_frob hp a b
  | single a r =>
    have := Fact.mk hp
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ p - r) p).1 (by simp)
    refine ⟨.single (p • a) c, ?_⟩
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.mapDomain_single, ← AddMonoidAlgebra.single_sub, hc, ← nsmul_eq_mul (p : ℕ) (AddMonoidAlgebra.single _ _)]
    simp
theorem eq_small {p d : ℕ} (hp : 2 * d < p) {f g : AddMonoidAlgebra ℤ G} (h : (p : AddMonoidAlgebra ℤ G) ∣ f - g)
    (a : ∀ x, |f.coeff x| ≤ d) (b : ∀ x, |g.coeff x| ≤ d) : f = g := by
  obtain ⟨c, hc⟩ := h
  ext x
  have e : f.coeff x - g.coeff x = p * c.coeff x := by
    have := congrArg (fun f => f.coeff x) hc
    rw [← nsmul_eq_mul] at this
    simpa only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul (α := ℤ)] using this
  refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ⟨_, e⟩ ?_)
  have := abs_le.1 (a x); have := abs_le.1 (b x)
  rw [abs_lt]; constructor <;> omega
theorem big_ind {c : ℕ} {P : ℕ → Prop} (h1 : P 1) (hs : ∀ p l, p.Prime → c < p → l ≠ 0 → P l → P (p * l)) (j : ℕ) : P (1 + c.factorial * j) := by
  suffices ∀ l, l ≠ 0 → (∀ p, p.Prime → p ∣ l → c < p) → P l from this _ (by omega) fun p hp d => by
    by_contra! k
    exact hp.not_dvd_one ((Nat.dvd_add_left (((hp.dvd_factorial).2 k).mul_right j)).1 d)
  intro l
  induction l using induction_on_primes with
  | zero => simp
  | one => exact fun _ _ => h1
  | prime_mul p l hp ih =>
    intro z h
    have z' : l ≠ 0 := right_ne_zero_of_mul z
    exact hs p l hp (h p hp (dvd_mul_right _ _)) z' (ih z' fun q hq d => h q hq (d.mul_left _))
end UnramifiedPlaces.BasedRingRigidity.K
