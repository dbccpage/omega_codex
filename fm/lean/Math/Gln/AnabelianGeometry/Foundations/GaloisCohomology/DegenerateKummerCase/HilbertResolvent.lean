import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.Reduction

noncomputable section

namespace PadicSections
namespace G

private theorem iterate_mem_subfield {Om : Type} [Field Om] (S : Subfield Om) (σ : Om →+* Om)
    (hS : ∀ x ∈ S, σ x ∈ S) (n : ℕ) : ∀ x ∈ S, σ^[n] x ∈ S := by
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih => intro x hx; rw [Function.iterate_succ_apply']; exact hS _ (ih x hx)

private theorem iterate_eq_self_of_map_eq {Om : Type} [Field Om] (σ : Om →+* Om) (ζ : Om) (hζ : σ ζ = ζ)
    (n : ℕ) : σ^[n] ζ = ζ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hζ]

private def lagrangeResolventSum {Om : Type} [Field Om] (σ : Om →+* Om) (l : ℕ) (ζ a : Om) (k : ℕ) : Om :=
  ∑ i ∈ Finset.range l, ζ ^ (k * i) * σ^[i] a

private theorem pow_mul_map_lagrangeResolventSum {Om : Type} [Field Om] (σ : Om →+* Om) (l : ℕ) (ζ a : Om)
    (hl : ζ ^ l = 1) (hζ : σ ζ = ζ) (ha : σ^[l] a = a) (k : ℕ) :
    ζ ^ k * σ (lagrangeResolventSum σ l ζ a k) = lagrangeResolventSum σ l ζ a k := by
  unfold lagrangeResolventSum
  rw [map_sum, Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range l, ζ ^ k * σ (ζ ^ (k * i) * σ^[i] a) =
      ζ ^ (k * (i + 1)) * σ^[i + 1] a := by
    intro i _
    rw [map_mul, map_pow, hζ, Function.iterate_succ_apply', ← mul_assoc, ← pow_add]
    ring_nf
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ i ∈ Finset.range (l + 1), ζ ^ (k * i) * σ^[i] a =
      ∑ i ∈ Finset.range l, ζ ^ (k * (i + 1)) * σ^[i + 1] a + ζ ^ (k * 0) * σ^[0] a :=
    Finset.sum_range_succ' (fun i => ζ ^ (k * i) * σ^[i] a) l
  have h3 : ∑ i ∈ Finset.range (l + 1), ζ ^ (k * i) * σ^[i] a =
      ∑ i ∈ Finset.range l, ζ ^ (k * i) * σ^[i] a + ζ ^ (k * l) * σ^[l] a :=
    Finset.sum_range_succ (fun i => ζ ^ (k * i) * σ^[i] a) l
  have h4 : ζ ^ (k * l) * σ^[l] a = ζ ^ (k * 0) * σ^[0] a := by
    rw [ha, mul_comm k l, pow_mul, hl, one_pow]; simp
  linear_combination h3 - h2 + h4

private theorem sum_lagrangeResolventSum {Om : Type} [Field Om] (σ : Om →+* Om) (l : ℕ) (ζ a : Om)
    (hl : l.Prime) (hp : IsPrimitiveRoot ζ l) :
    ∑ k ∈ Finset.range l, lagrangeResolventSum σ l ζ a k = (l : Om) * a := by
  unfold lagrangeResolventSum
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ Finset.range l, (∑ k ∈ Finset.range l, ζ ^ (k * i) * σ^[i] a) =
      if i = 0 then (l : Om) * a else 0 := by
    intro i hi
    rw [← Finset.sum_mul]
    split_ifs with h0
    · subst h0; simp
    · have hi' : i < l := Finset.mem_range.1 hi
      have hcop : Nat.Coprime i l :=
        (Nat.coprime_comm.1 ((Nat.coprime_of_lt_prime h0 hi' hl)))
      have hpi : IsPrimitiveRoot (ζ ^ i) l := hp.pow_of_coprime i hcop
      have hg : ∑ k ∈ Finset.range l, ζ ^ (k * i) = 0 := by
        have := hpi.geom_sum_eq_zero hl.one_lt
        rw [← this]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← pow_mul, mul_comm]
      rw [hg, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range l) 0]
  simp [hl.pos]

theorem hilbertNinetyPrimeOrder_holds : HilbertNinetyPrimeOrder := by
  intro Om _ S σ l hl hS hit hmv ζ hζS hp hζ
  obtain ⟨x0, hx0, hmv0⟩ := hmv
  have hl1 : ζ ^ l = 1 := hp.pow_eq_one
  have hvS : ∀ k, lagrangeResolventSum σ l ζ x0 k ∈ S := by
    intro k
    unfold lagrangeResolventSum
    exact Subfield.sum_mem _ fun i _ =>
      Subfield.mul_mem _ (Subfield.pow_mem _ hζS _) (iterate_mem_subfield S σ hS i x0 hx0)
  have heig := pow_mul_map_lagrangeResolventSum σ l ζ x0 hl1 hζ (hit x0 hx0)
  have hex : ∃ k, 1 ≤ k ∧ k < l ∧ lagrangeResolventSum σ l ζ x0 k ≠ 0 := by
    by_contra hno
    push Not at hno
    have hs := sum_lagrangeResolventSum σ l ζ x0 hl hp
    have hsplit := Finset.sum_range_succ' (fun k => lagrangeResolventSum σ l ζ x0 k) (l - 1)
    rw [Nat.sub_add_cancel hl.one_lt.le] at hsplit
    have hz : ∑ k ∈ Finset.range (l - 1), lagrangeResolventSum σ l ζ x0 (k + 1) = 0 :=
      Finset.sum_eq_zero fun k hk => hno (k + 1) (by omega)
        (by have := Finset.mem_range.1 hk; omega)
    rw [hz, zero_add] at hsplit
    have h0 := heig 0
    rw [pow_zero, one_mul] at h0
    have hfix : σ ((l : Om) * x0) = (l : Om) * x0 := by
      rw [← hs, hsplit]; exact h0
    have : NeZero l := ⟨hl.ne_zero⟩
    have := hp.neZero'
    rw [map_mul, map_natCast] at hfix
    exact hmv0 (mul_left_cancel₀ (NeZero.ne (l : Om)) hfix)
  obtain ⟨k, hk1, hkl, hv0⟩ := hex
  set v := lagrangeResolventSum σ l ζ x0 k with hvdef
  have hσv : σ v = ζ ^ (l - k) * v := by
    have h := heig k
    rw [← hvdef] at h
    calc σ v = ζ ^ (l - k) * (ζ ^ k * σ v) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkl.le, hl1, one_mul]
      _ = ζ ^ (l - k) * v := by rw [h]
  have hcop : Nat.Coprime (l - k) l :=
    Nat.coprime_comm.1 (Nat.coprime_of_lt_prime (by omega) (by omega) hl)
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hl.one_lt
  refine ⟨v ^ j, Subfield.pow_mem _ (hvS k) _, pow_ne_zero _ hv0, ?_⟩
  rw [map_pow, hσv, mul_pow, ← pow_mul]
  congr 1
  rw [← Nat.div_add_mod ((l - k) * j) l, hj, pow_add, pow_mul, hl1, one_pow, one_mul, pow_one]

end G
end PadicSections
