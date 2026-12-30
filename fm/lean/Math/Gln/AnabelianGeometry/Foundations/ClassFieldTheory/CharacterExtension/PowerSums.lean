import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finite_places_deg_dvd₂ (hP : DivisorPlaceFiniteness ka K) (m : ℕ) (hm : 1 ≤ m) :
    {x : B.HPlace ka K | x.deg ∣ m}.Finite := by
  obtain ⟨C, hC⟩ := hP.2.2
  refine ((Set.finite_Iic m).biUnion fun n _ => (hC n).1).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Iic]
  exact ⟨x.deg, Nat.le_of_dvd (by omega) hx, rfl⟩

theorem tS_eq_sum_filter_deg_dvd {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (y : HE.GK K → R) (ch : Ide ka K →* Rˣ) (m : ℕ) (P : Finset (B.HPlace ka K))
    (hP : ∀ x : B.HPlace ka K, x.deg ∣ m → x ∈ P) :
    tS pi S y ch m = ∑ x ∈ P with x ∉ S ∧ x.deg ∣ m,
      (x.deg : R) * (ch (piE pi (Finsupp.single x 1)) : R) ^ (m / x.deg) * y (frX x ^ (m / x.deg)) := by
  unfold tS
  have hset : {x : B.HPlace ka K | x ∉ S ∧ x.deg ∣ m} =
      ((P.filter fun x => x ∉ S ∧ x.deg ∣ m : Finset (B.HPlace ka K)) : Set (B.HPlace ka K)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    constructor
    · intro h; exact ⟨hP x h.2, h⟩
    · intro h; exact h.2
  rw [← finsum_mem_coe_finset, ← hset]
  rfl

theorem multisetPowerSum_add {R : Type} [CommRing R] (A B' : Multiset R) (m : ℕ) :
    ps (A + B') m = ps A m + ps B' m := by
  simp [ps, Multiset.map_add, Multiset.sum_add]

theorem multisetPowerSum_zero {R : Type} [CommRing R] (m : ℕ) : ps (0 : Multiset R) m = 0 := by
  simp [ps]

theorem ps_mapPow {R : Type} [CommRing R] (A : Multiset R) (L m : ℕ) :
    ps (A.map fun b => b ^ L) m = ps A (L * m) := by
  simp [ps, Multiset.map_map, pow_mul]

theorem multisetPowerSum_replicate {R : Type} [CommRing R] (d : ℕ) (a : R) (m : ℕ) :
    ps (Multiset.replicate d a) m = (d : R) * a ^ m := by
  simp [ps, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

theorem multisetPowerSum_finset_sum {R : Type} [CommRing R] {ι : Type} (s : Finset ι) (A : ι → Multiset R)
    (m : ℕ) : ps (∑ i ∈ s, A i) m = ∑ i ∈ s, ps (A i) m := by
  induction s using Finset.induction_on with
  | empty => simp [multisetPowerSum_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, multisetPowerSum_add, ih]

theorem heckeTraceSum_remove_places {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ)
    (S M : Finset (B.HPlace ka K)) (hSM : S ⊆ M) (ch : Ide ka K →* Rˣ) (L : ℕ)
    (hL : ∀ x ∈ M, x.deg ∣ L) (m : ℕ) (P : Finset (B.HPlace ka K))
    (hP : ∀ x : B.HPlace ka K, x.deg ∣ L * m → x ∈ P) :
    tS pi S (fun _ => (1 : R)) ch (L * m) = tS pi M (fun _ => (1 : R)) ch (L * m) +
      ps (∑ x ∈ M \ S, Multiset.replicate x.deg
        ((ch (piE pi (Finsupp.single x 1)) : R) ^ (L / x.deg))) m := by
  rw [tS_eq_sum_filter_deg_dvd pi S _ ch _ P hP, tS_eq_sum_filter_deg_dvd pi M _ ch _ P hP, multisetPowerSum_finset_sum]
  have hsplit : (P.filter fun x => x ∉ S ∧ x.deg ∣ L * m) =
      (P.filter fun x => x ∉ M ∧ x.deg ∣ L * m) ∪ (M \ S) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxP, hxS, hd⟩
      by_cases hxM : x ∈ M
      · exact Or.inr ⟨hxM, hxS⟩
      · exact Or.inl ⟨hxP, hxM, hd⟩
    · rintro (⟨hxP, hxM, hd⟩ | ⟨hxM, hxS⟩)
      · exact ⟨hxP, fun h => hxM (hSM h), hd⟩
      · have hd : x.deg ∣ L * m := Dvd.dvd.mul_right (hL x hxM) m
        exact ⟨hP x hd, hxS, hd⟩
  have hdisj : Disjoint (P.filter fun x => x ∉ M ∧ x.deg ∣ L * m) (M \ S) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1
    exact hx1.2.1 (Finset.mem_sdiff.mp hx2).1
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [multisetPowerSum_replicate, mul_one]
  obtain ⟨j, hj⟩ := hL x (Finset.mem_sdiff.mp hx).1
  rcases Nat.eq_zero_or_pos x.deg with h0 | hpos
  · simp [h0]
  · have : L * m / x.deg = L / x.deg * m := by
      rw [hj, mul_assoc, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
    rw [this, pow_mul]

end FunctionFieldLFunctionRoots
end G
end PadicSections
