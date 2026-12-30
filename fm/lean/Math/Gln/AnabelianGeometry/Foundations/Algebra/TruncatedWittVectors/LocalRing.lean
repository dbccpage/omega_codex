import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittVectors.Units

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittLocalRing

open KummerReductionSourceData Hzk

variable {p : ℕ} [Fact p.Prime]

theorem false_of_not_isUnit_prime_of_mul_eq_one (S : Subring (PadicAlgCl p)) (hp : ¬ IsUnit (p : S)) (v : PadicAlgCl p)
    (hv : v ∈ S) (h : (p : PadicAlgCl p) * v = 1) : False := by
  apply hp
  refine IsUnit.of_mul_eq_one (⟨v, hv⟩ : S) ?_
  apply Subtype.ext
  rw [Subring.coe_mul, Subring.coe_one, Subring.coe_natCast]
  exact h

theorem exists_inv_prime_mem_of_isUnit (S : Subring (PadicAlgCl p)) (hp : IsUnit (p : S)) :
    ∃ v ∈ S, (p : PadicAlgCl p) * v = 1 := by
  obtain ⟨u, hu⟩ := hp
  refine ⟨((u⁻¹ : Sˣ) : S), SetLike.coe_mem _, ?_⟩
  have h1 : ((u : S) * ((u⁻¹ : Sˣ) : S)) = 1 := u.mul_inv
  rw [hu] at h1
  have h2 := congrArg Subtype.val h1
  rw [Subring.coe_mul, Subring.coe_one, Subring.coe_natCast] at h2
  exact h2

theorem isUnit_or_prime_dvd_of_subring_le {S T : Subring (PadicAlgCl p)} (hle : S ≤ T)
    (hS : ∀ y : S, IsUnit y ∨ (p : S) ∣ y) (x : T) (hx : (x : PadicAlgCl p) ∈ S) :
    IsUnit x ∨ (p : T) ∣ x := by
  have e : Subring.inclusion hle ⟨x, hx⟩ = x := Subtype.ext rfl
  rcases hS ⟨x, hx⟩ with hu | hd
  · left; rw [← e]; exact hu.map _
  · right; rw [← e, ← map_natCast (Subring.inclusion hle) p]; exact map_dvd _ hd

theorem wf_one_isUnit_or_prime_dvd (k : Type) [Field k] [CharP k p] (om : TeichmullerMapData k p) (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsUnit (p : TeichmullerWittSubring k om 1) ∧ ∀ x : TeichmullerWittSubring k om 1, IsUnit x ∨ (p : TeichmullerWittSubring k om 1) ∣ x := by
  have down : ∀ v : PadicAlgCl p, v ∈ TeichmullerWittSubring k om 1 →
      ∃ m, 1 ≤ n * m ∧ v ∈ TeichmullerWittSubring k om (p ^ (n * m)) := by
    intro v hv
    obtain ⟨m, hm, h⟩ := exists_mem_wf_prime_pow_pow k om n 1 v hv
    refine ⟨m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [pow_mul]; exact h
  refine ⟨fun hu => ?_, fun x => ?_⟩
  · obtain ⟨v, hv, h⟩ := exists_inv_prime_mem_of_isUnit _ hu
    obtain ⟨m, hN, hvm⟩ := down v hv
    exact false_of_not_isUnit_prime_of_mul_eq_one _ (wf_prime_pow_isUnit_or_prime_dvd k om (n * m) hN).1 v hvm h
  · obtain ⟨m, hN, h⟩ := down x x.2
    exact isUnit_or_prime_dvd_of_subring_le (wf_le_wf_one k om _) (wf_prime_pow_isUnit_or_prime_dvd k om (n * m) hN).2 x h

theorem wf_pow_pow_isUnit_or_prime_dvd (k : Type) [Field k] [CharP k p] (om : TeichmullerMapData k p) (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) : ¬ IsUnit (p : TeichmullerWittSubring k om ((p ^ n) ^ j)) ∧
      ∀ x : TeichmullerWittSubring k om ((p ^ n) ^ j), IsUnit x ∨ (p : TeichmullerWittSubring k om ((p ^ n) ^ j)) ∣ x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact wf_one_isUnit_or_prime_dvd k om n hn
  · have hN : 1 ≤ n * j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hF := wf_prime_pow_isUnit_or_prime_dvd k om (n * j) hN
    have e : TeichmullerWittSubring k om ((p ^ n) ^ j) = TeichmullerWittSubring k om (p ^ (n * j)) := by rw [pow_mul]
    have key : ∀ S T : Subring (PadicAlgCl p), S = T →
        (¬ IsUnit (p : T) ∧ ∀ x : T, IsUnit x ∨ (p : T) ∣ x) →
        ¬ IsUnit (p : S) ∧ ∀ x : S, IsUnit x ∨ (p : S) ∣ x := by
      rintro S T rfl h; exact h
    exact key _ _ e hF

theorem truncatedWittLocal_holds : PadicSections.G.GeoOfTrU.TruncatedWittIsLocalRing := by
  intro p _ k _ _ _ om _ q j κ hq hκ
  obtain ⟨n, hn, hc⟩ := exists_natCard_eq_prime_pow (p := p) k
  have hqn : q = p ^ n := hq.trans hc
  subst hqn
  have hF := wf_pow_pow_isUnit_or_prime_dvd k om n hn j
  exact Hzk.isLocalRing_quotient_pow hF.1 hF.2 κ hκ

end TruncatedWittLocalRing
end G
end PadicSections
