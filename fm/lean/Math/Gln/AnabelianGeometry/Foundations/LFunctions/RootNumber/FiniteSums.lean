import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finite_places_deg_dvd (hF : DivisorPlaceFiniteness ka K) (m : ℕ) :
    {x : B.HPlace ka K | 0 < m ∧ x.deg ∣ m}.Finite := by
  obtain ⟨_, _, C, hC⟩ := hF
  have hsub : {x : B.HPlace ka K | 0 < m ∧ x.deg ∣ m} ⊆
      ⋃ d ∈ Finset.range (m + 1), {x : B.HPlace ka K | x.deg = d} := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, exists_prop]
    exact ⟨x.deg, Nat.lt_succ_of_le (Nat.le_of_dvd hx.1 hx.2), rfl⟩
  exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun d _ => (hC d).1) hsub

def placesDegreeDvd (hF : DivisorPlaceFiniteness ka K) (m : ℕ) : Finset (B.HPlace ka K) := (finite_places_deg_dvd hF m).toFinset

theorem mem_placesDegreeDvd_iff (hF : DivisorPlaceFiniteness ka K) {m : ℕ} (hm : 0 < m) (x : B.HPlace ka K) :
    x ∈ placesDegreeDvd hF m ↔ x.deg ∣ m := by
  simp [placesDegreeDvd, hm]

def traceSumTerm (pi : B.HPlace ka K → Kˣ) (y : HE.GK K → PadicAlgCl l)
    (χ : Ide ka K →* (PadicAlgCl l)ˣ) (m : ℕ) (x : B.HPlace ka K) : PadicAlgCl l :=
  (x.deg : PadicAlgCl l) * (χ (piE pi (Finsupp.single x 1)) : PadicAlgCl l) ^ (m / x.deg) *
    y (frX x ^ (m / x.deg))

theorem tS_eq_sum_traceSumTerm (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (y : HE.GK K → PadicAlgCl l) (χ : Ide ka K →* (PadicAlgCl l)ˣ) {m : ℕ} (hm : 0 < m) :
    tS pi S y χ m = ∑ x ∈ placesDegreeDvd hF m, if x ∉ S then traceSumTerm pi y χ m x else 0 := by
  have hx : ∀ x, (∑ᶠ (_ : x ∉ S ∧ x.deg ∣ m), traceSumTerm pi y χ m x) =
      if x ∉ S ∧ x.deg ∣ m then traceSumTerm pi y χ m x else 0 := by
    intro x
    by_cases h : x ∉ S ∧ x.deg ∣ m
    · rw [if_pos h, finsum_eq_single (fun _ => traceSumTerm pi y χ m x) h (fun j hj => absurd rfl hj)]
    · rw [if_neg h]
      have : IsEmpty (x ∉ S ∧ x.deg ∣ m) := isEmpty_Prop.2 h
      exact finsum_of_isEmpty _
  change (∑ᶠ (x : B.HPlace ka K) (_ : x ∉ S ∧ x.deg ∣ m), traceSumTerm pi y χ m x) = _
  simp only [hx]
  rw [finsum_eq_sum_of_support_subset _ (s := placesDegreeDvd hF m)]
  · refine Finset.sum_congr rfl fun x hxs => ?_
    have hd := (mem_placesDegreeDvd_iff hF hm x).1 hxs
    by_cases h : x ∈ S <;> simp [h, hd]
  · intro x hxs
    rw [Function.mem_support] at hxs
    have : x.deg ∣ m := by
      by_contra h
      exact hxs (if_neg fun h' => h h'.2)
    exact (mem_placesDegreeDvd_iff hF hm x).2 this

theorem tS_sub_fun (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (y1 y2 : HE.GK K → PadicAlgCl l) (χ : Ide ka K →* (PadicAlgCl l)ˣ) {m : ℕ} (hm : 0 < m) :
    tS pi S (fun t => y1 t - y2 t) χ m = tS pi S y1 χ m - tS pi S y2 χ m := by
  rw [tS_eq_sum_traceSumTerm hF pi S _ χ hm, tS_eq_sum_traceSumTerm hF pi S _ χ hm, tS_eq_sum_traceSumTerm hF pi S _ χ hm,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [traceSumTerm, mul_sub]

theorem tS_const_mul (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (c : PadicAlgCl l) (y : HE.GK K → PadicAlgCl l) (χ : Ide ka K →* (PadicAlgCl l)ˣ) {m : ℕ}
    (hm : 0 < m) : tS pi S (fun t => c * y t) χ m = c * tS pi S y χ m := by
  rw [tS_eq_sum_traceSumTerm hF pi S _ χ hm, tS_eq_sum_traceSumTerm hF pi S _ χ hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [traceSumTerm]; ring

theorem norm_traceSumTerm_le (pi : B.HPlace ka K → Kˣ) (y : HE.GK K → PadicAlgCl l)
    (χ : Ide ka K →* (PadicAlgCl l)ˣ) (hχ : ∀ z, ‖(χ z : PadicAlgCl l)‖ = 1) {Bd : ℝ}
    (hy : ∀ t, ‖y t‖ ≤ Bd) (m : ℕ) (x : B.HPlace ka K) :
    ‖traceSumTerm pi y χ m x‖ ≤ ‖(x.deg : PadicAlgCl l)‖ * Bd := by
  rw [traceSumTerm, norm_mul, norm_mul, norm_pow, hχ, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _)

theorem norm_tS_le (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (y : HE.GK K → PadicAlgCl l) (χ : Ide ka K →* (PadicAlgCl l)ˣ)
    (hχ : ∀ z, ‖(χ z : PadicAlgCl l)‖ = 1) {Bd : ℝ} (hB : 0 ≤ Bd) (hy : ∀ t, ‖y t‖ ≤ Bd) {m : ℕ}
    (hm : 0 < m) : ‖tS pi S y χ m‖ ≤ Bd := by
  rw [tS_eq_sum_traceSumTerm hF pi S y χ hm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun x _ => ?_
  split_ifs
  · simpa using hB
  · refine (norm_traceSumTerm_le pi y χ hχ hy m x).trans ?_
    exact mul_le_of_le_one_left hB (IsUltrametricDist.norm_natCast_le_one _ _)

theorem prime_pow_dvd_of_dvd_of_not_dvd_pred {d e n : ℕ} (hl : l.Prime) (hn : 1 ≤ n) (h1 : d ∣ e * l ^ n)
    (h2 : ¬ d ∣ e * l ^ (n - 1)) : l ^ n ∣ d := by
  by_contra h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h (dvd_zero _)
  set a := d.factorization l
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self d l
  have hcop : Nat.Coprime l (d / l ^ a) := Nat.coprime_ordCompl hl hd0
  have ha : a < n := by
    by_contra ha
    exact h ((pow_dvd_pow l (not_lt.1 ha)).trans (Nat.ordProj_dvd d l))
  have hd' : d / l ^ a ∣ e := by
    have : d / l ^ a ∣ e * l ^ n := (Nat.ordCompl_dvd d l).trans h1
    exact (Nat.Coprime.pow_right n hcop.symm).dvd_of_dvd_mul_right this
  apply h2
  rw [← hsplit, mul_comm e]
  exact mul_dvd_mul (pow_dvd_pow l (by omega)) hd'

end FunctionFieldLFunctionRoots
end G
end PadicSections
