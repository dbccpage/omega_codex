import Mathlib
set_option autoImplicit false
open Complex Polynomial
noncomputable section
namespace ArtinGaloisProofs.a12_as

def psum (A : Multiset ℂ) (m : ℕ) : ℂ := (A.map (· ^ m)).sum

def eulerProductValue (A : Multiset ℂ) (X : ℂ) : ℂ := (A.map fun a => 1 - a * X).prod

theorem hasSum_log1 (y : ℂ) (hy : ‖y‖ < 1) : HasSum (fun m : ℕ => y ^ m / m) (-Complex.log (1 - y)) :=
  Complex.hasSum_taylorSeries_neg_log hy

theorem exp_neg_log1 (y : ℂ) (hy : ‖y‖ < 1) : Complex.exp (-Complex.log (1 - y)) = (1 - y)⁻¹ := by
  have h : (1 - y) ≠ 0 := by
    intro h; have : y = 1 := by linear_combination -h
    rw [this, norm_one] at hy; exact lt_irrefl _ hy
  rw [Complex.exp_neg, Complex.exp_log h]

theorem hasSum_multiset_map_sum {ι : Type} (s : Multiset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ) (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun m => (s.map fun i => f i m).sum) (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [hasSum_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))

theorem exp_multiset_sum_map {ι : Type} (s : Multiset ι) (g : ι → ℂ) :
    Complex.exp (s.map g).sum = (s.map fun i => Complex.exp (g i)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Complex.exp_add, ih]

theorem euler_one (A : Multiset ℂ) (y : ℂ) (hA : ∀ a ∈ A, ‖a * y‖ < 1) :
    ∃ L : ℂ, HasSum (fun m : ℕ => psum A m * y ^ m / m) L ∧ Complex.exp L = (eulerProductValue A y)⁻¹ := by
  refine ⟨(A.map fun a => -Complex.log (1 - a * y)).sum, ?_, ?_⟩
  · have h := hasSum_multiset_map_sum A (fun a m => (a * y) ^ m / m) (fun a => -Complex.log (1 - a * y))
      (fun a ha => hasSum_log1 _ (hA a ha))
    refine h.congr_fun fun m => ?_
    unfold psum
    simp only [mul_pow, div_eq_mul_inv, Multiset.sum_map_mul_right]
  · rw [exp_multiset_sum_map]
    unfold eulerProductValue
    rw [← Multiset.prod_map_inv]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => exp_neg_log1 _ (hA a ha))

def multisetTensor (A B : Multiset ℂ) : Multiset ℂ := A.bind fun a => B.map (a * ·)

theorem psum_tens (A B : Multiset ℂ) (m : ℕ) : psum (multisetTensor A B) m = psum A m * psum B m := by
  unfold psum multisetTensor
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun b _ => by simp [mul_pow]

theorem euler_split (A B : Multiset ℂ) (X : ℂ) (h : ∀ a ∈ A, ∀ b ∈ B, ‖a * b * X‖ < 1) :
    ∃ L : ℂ, HasSum (fun m : ℕ => psum A m * psum B m * X ^ m / m) L ∧ Complex.exp L = (eulerProductValue (multisetTensor A B) X)⁻¹ := by
  obtain ⟨L, hL, hE⟩ := euler_one (multisetTensor A B) X (fun c hc => by
    unfold multisetTensor at hc
    obtain ⟨a, ha, hc⟩ := Multiset.mem_bind.1 hc
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hc
    exact h a ha b hb)
  exact ⟨L, hL.congr_fun fun m => by rw [psum_tens], hE⟩

def pairs (A : Multiset ℂ) : Multiset ℂ := (A.powersetCard 2).map Multiset.prod

theorem psum_sq (A : Multiset ℂ) (m : ℕ) : psum A m ^ 2 = psum A (2 * m) + 2 * psum (pairs A) m := by
  induction A using Multiset.induction_on with
  | empty =>
    have h0 : Multiset.powersetCard 2 (0 : Multiset ℂ) = 0 := Multiset.powersetCard_eq_empty _ (by simp)
    simp [psum, pairs, h0]
  | cons a A ih =>
    have hp : pairs (a ::ₘ A) = pairs A + A.map (a * ·) := by
      unfold pairs
      rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.map_map]
      congr 1
      rw [Multiset.powersetCard_one, Multiset.map_map]
      exact Multiset.map_congr rfl fun b _ => by simp
    have e1 : psum (a ::ₘ A) m = a ^ m + psum A m := by simp [psum]
    have e2 : psum (a ::ₘ A) (2 * m) = a ^ (2 * m) + psum A (2 * m) := by simp [psum]
    have e3 : psum (pairs (a ::ₘ A)) m = psum (pairs A) m + a ^ m * psum A m := by
      rw [hp]; unfold psum
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, ← Multiset.sum_map_mul_left]
      congr 2
      exact Multiset.map_congr rfl fun b _ => by simp [mul_pow]
    rw [e1, e2, e3, pow_mul]
    linear_combination ih

theorem euler_inert (A : Multiset ℂ) (Y : ℂ) (h1 : ∀ a ∈ A, ‖a * Y‖ < 1) (h2 : ∀ c ∈ pairs A, ‖c * Y ^ 2‖ < 1) :
    ∃ L : ℂ, HasSum (fun m : ℕ => (if Odd m then psum A m * Y ^ m / m else 0) + psum A m ^ 2 * (Y ^ 2) ^ m / m / 2) L ∧
      Complex.exp L = (eulerProductValue A Y * eulerProductValue (pairs A) (Y ^ 2))⁻¹ := by
  obtain ⟨L1, hL1, hE1⟩ := euler_one A Y h1
  obtain ⟨L2, hL2, hE2⟩ := euler_one (pairs A) (Y ^ 2) h2
  set g : ℕ → ℂ := fun m => psum A m * Y ^ m / m with hg
  have hs := hL1.summable
  have hev : Summable fun m => g (2 * m) := hs.comp_injective (fun a b h => by omega)
  have hod : Summable fun m => g (2 * m + 1) := hs.comp_injective (fun a b h => by omega)
  have hsplit : L1 = (∑' m, g (2 * m)) + ∑' m, g (2 * m + 1) :=
    (hL1.unique ((hev.hasSum).even_add_odd hod.hasSum))
  have hodd : HasSum (fun m : ℕ => if Odd m then g m else 0) (∑' m, g (2 * m + 1)) := by
    have hi : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by simp only at h; omega
    refine (hi.hasSum_iff (f := fun m : ℕ => if Odd m then g m else 0) fun x hx => ?_).1 ?_
    · rw [if_neg]; rintro ⟨k, rfl⟩; exact hx ⟨k, by ring⟩
    · refine hod.hasSum.congr_fun fun m => ?_
      simp only [Function.comp]; rw [if_pos ⟨m, rfl⟩]
  have hevs : HasSum (fun m : ℕ => g (2 * m)) (∑' m, g (2 * m)) := hev.hasSum
  refine ⟨L1 + L2, ?_, ?_⟩
  · rw [hsplit]
    refine ((hevs.add hodd).add hL2).congr_fun fun m => ?_
    simp only [hg]
    rw [psum_sq]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast
      split_ifs
      · field_simp; ring
      · field_simp; ring
  · rw [Complex.exp_add, hE1, hE2, mul_inv]

end ArtinGaloisProofs.a12_as
