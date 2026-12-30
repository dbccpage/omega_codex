import Mathlib

namespace PadicSections
namespace MagnusRankThree

theorem addMonoidEnd_sum_apply₂ {A : Type} [AddCommGroup A] (s : Finset ℕ) (f : ℕ → AddMonoid.End A)
    (y : A) : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := AddMonoidHom.finsetSum_apply _ _ _

theorem addMonoidEnd_sub_apply {A : Type} [AddCommGroup A] (f g : AddMonoid.End A) (y : A) :
    (f - g) y = f y - g y := AddMonoidHom.sub_apply _ _ _

theorem pow_mem_filtration_add_mul {A : Type} [AddCommGroup A] (F : ℕ → AddSubgroup A)
    (M : AddMonoid.End A) (t : ℕ) (hM : ∀ d, ∀ x ∈ F d, M x ∈ F (d + t)) (k : ℕ) :
    ∀ d, ∀ x ∈ F d, (M ^ k) x ∈ F (d + k * t) := by
  induction k with
  | zero => intro d x hx; simpa using hx
  | succ k ih =>
    intro d x hx
    rw [pow_succ, AddMonoid.End.coe_mul, Function.comp_apply]
    have := ih (d + t) (M x) (hM d x hx)
    rwa [show d + t + k * t = d + (k + 1) * t by ring] at this

theorem add_one_pow_prime_sub_one_mem_filtration {A : Type} [AddCommGroup A] (p : ℕ) (hp : p.Prime)
    (F : ℕ → AddSubgroup A) (hanti : ∀ a b, a ≤ b → F b ≤ F a)
    (hpm : ∀ d, ∀ x ∈ F d, p • x ∈ F (d + 1))
    (M : AddMonoid.End A) (t : ℕ) (ht : 1 ≤ t) (hM : ∀ d, ∀ x ∈ F d, M x ∈ F (d + t)) :
    ∀ d, ∀ x ∈ F d, ((M + 1) ^ p - 1) x ∈ F (d + t + 1) := by
  intro d x hx
  rw [(Commute.one_right M).add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  rw [addMonoidEnd_sum_apply₂]
  refine AddSubgroup.sum_mem _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [AddMonoid.End.coe_mul, Function.comp_apply, AddMonoid.End.natCast_apply, map_nsmul]
  have hz := pow_mem_filtration_add_mul F M t hM (m + 1) d x hx
  have h1 : t ≤ (m + 1) * t := Nat.le_mul_of_pos_left t (by omega)
  rcases Nat.lt_or_ge (m + 1) p with h | h
  · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) h
    rw [hq, mul_nsmul]
    exact AddSubgroup.nsmul_mem _ (hanti (d + t + 1) (d + (m + 1) * t + 1) (by omega) (hpm _ _ hz)) _
  · have he : m + 1 = p := by omega
    rw [he, Nat.choose_self, one_smul]
    have h2 : 2 * t ≤ p * t := Nat.mul_le_mul_right t hp.two_le
    rw [he] at hz
    exact hanti _ _ (by omega) hz

theorem pow_prime_pow_sub_one_mem_filtration {A : Type} [AddCommGroup A] (p : ℕ) (hp : p.Prime)
    (F : ℕ → AddSubgroup A) (hanti : ∀ a b, a ≤ b → F b ≤ F a)
    (hpm : ∀ d, ∀ x ∈ F d, p • x ∈ F (d + 1))
    (T : AddMonoid.End A) (hT : ∀ d, ∀ x ∈ F d, (T - 1) x ∈ F (d + 1)) (n : ℕ) :
    ∀ d, ∀ x ∈ F d, (T ^ p ^ n - 1) x ∈ F (d + n + 1) := by
  induction n with
  | zero => intro d x hx; simpa using hT d x hx
  | succ n ih =>
    intro d x hx
    have h := add_one_pow_prime_sub_one_mem_filtration p hp F hanti hpm (T ^ p ^ n - 1) (n + 1) (by omega) ih d x hx
    rwa [sub_add_cancel, ← pow_mul, ← pow_succ, show d + (n + 1) + 1 = d + (n + 1) + 1 from rfl] at h

end MagnusRankThree
end PadicSections
