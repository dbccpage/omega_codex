import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.FiniteProductCoefficients

noncomputable section

open PowerSeries

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {R : Type} [CommRing R] {I : Type}

def degreeWeightedFinsupp (dg : I → ℕ) (E : I →₀ ℕ) : I →₀ ℕ :=
  Finsupp.onFinset E.support (fun x => E x * dg x)
    (fun x hx => Finsupp.mem_support_iff.mpr (fun h => hx (by simp [h])))

theorem degreeWeightedFinsupp_apply (dg : I → ℕ) (E : I →₀ ℕ) (x : I) : degreeWeightedFinsupp dg E x = E x * dg x := by
  simp [degreeWeightedFinsupp]

theorem coeff_prod_eulerFactorSeries (dg : I → ℕ) (hdg : ∀ x, 1 ≤ dg x) (A : I → Multiset R)
    (S : Finset I) (n : ℕ) (hS : ∀ x, dg x ≤ n → x ∈ S) :
    coeff n (∏ x ∈ S, eulerFactorSeries dg hdg A x) =
      ∑ᶠ (E : I →₀ ℕ) (_ : (E.sum fun x k => k * dg x) = n), E.prod fun x k => hC (A x) k := by
  classical
  have hb : ∀ E : I →₀ ℕ, (E.sum fun x k => k * dg x) = n → E.support ⊆ S ∧ ∀ x, E x ≤ n := by
    intro E hE
    have hle : ∀ x, E x * dg x ≤ n := by
      intro x
      by_cases hx : x ∈ E.support
      · rw [← hE, Finsupp.sum]
        exact Finset.single_le_sum (f := fun y => E y * dg y) (fun _ _ => Nat.zero_le _) hx
      · simp [Finsupp.notMem_support_iff.mp hx]
    refine ⟨fun x hx => hS x ?_, fun x => ?_⟩
    · have h1 : 1 ≤ E x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
      have := hle x; nlinarith
    · have := hle x; have := hdg x; nlinarith
  set T := (S.finsupp fun _ => Finset.range (n + 1)).filter
      (fun E : I →₀ ℕ => (E.sum fun x k => k * dg x) = n) with hT
  have hmemT : ∀ E, E ∈ T ↔ (E.sum fun x k => k * dg x) = n := by
    intro E
    simp only [hT, Finset.mem_filter, Finset.mem_finsupp_iff, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨⟨(hb E h).1, fun x _ => Nat.lt_succ_of_le ((hb E h).2 x)⟩, h⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T) (fun {E} _ => (hmemT E).symm)]
  have hval : ∀ E ∈ T, (E.prod fun x k => hC (A x) k) =
      ∏ x ∈ S, coeff (degreeWeightedFinsupp dg E x) (eulerFactorSeries dg hdg A x) := by
    intro E hE
    rw [Finsupp.prod_of_support_subset E ((hb E ((hmemT E).mp hE)).1) _
      (fun x _ => hC_zero (A x))]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [eulerFactorSeries_coeff, degreeWeightedFinsupp_apply, if_pos (dvd_mul_left _ _),
      Nat.mul_div_cancel _ (hdg x)]
  rw [coeff_prod]
  symm
  refine Finset.sum_bij_ne_zero (fun E _ _ => degreeWeightedFinsupp dg E) ?_ ?_ ?_ ?_
  · intro E hE _
    have hE' := (hmemT E).mp hE
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, (Finsupp.support_onFinset_subset).trans (hb E hE').1⟩
    rw [← hE', Finsupp.sum_of_support_subset E (hb E hE').1 (fun x k => k * dg x)
      (fun _ _ => zero_mul _)]
    exact Finset.sum_congr rfl fun x _ => degreeWeightedFinsupp_apply dg E x
  · intro E1 _ _ E2 _ _ h
    ext x
    have := DFunLike.congr_fun h x
    rw [degreeWeightedFinsupp_apply, degreeWeightedFinsupp_apply] at this
    exact Nat.eq_of_mul_eq_mul_right (hdg x) this
  · intro l hl hne
    rw [Finset.mem_finsuppAntidiag] at hl
    have hl0 : ∀ x, x ∉ S → l x = 0 := fun x hx =>
      Finsupp.notMem_support_iff.mp (fun h => hx (hl.2 h))
    have hdv : ∀ x, dg x ∣ l x := by
      intro x
      by_cases hx : x ∈ S
      · by_contra h
        exact hne (Finset.prod_eq_zero hx (by rw [eulerFactorSeries_coeff, if_neg h]))
      · simp [hl0 x hx]
    let E : I →₀ ℕ := Finsupp.onFinset l.support (fun x => l x / dg x)
      (fun x hx => Finsupp.mem_support_iff.mpr (fun h => hx (by simp [h])))
    have hEl : ∀ x, E x * dg x = l x := fun x => by
      simp only [E, Finsupp.onFinset_apply]; exact Nat.div_mul_cancel (hdv x)
    have hES : E.support ⊆ S := (Finsupp.support_onFinset_subset).trans hl.2
    have hEdeg : (E.sum fun x k => k * dg x) = n := by
      rw [Finsupp.sum_of_support_subset E hES (fun x k => k * dg x) (fun _ _ => zero_mul _),
        ← hl.1]
      exact Finset.sum_congr rfl fun x _ => hEl x
    have hET : E ∈ T := (hmemT E).mpr hEdeg
    have hmul : degreeWeightedFinsupp dg E = l := by
      ext x; rw [degreeWeightedFinsupp_apply, hEl x]
    refine ⟨E, hET, ?_, hmul⟩
    rw [hval E hET, hmul]; exact hne
  · intro E hE _
    exact hval E hE

end FunctionFieldLFunctionRoots
end G
end PadicSections
