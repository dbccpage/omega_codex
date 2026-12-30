import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def DivisorsSupportedOn (S : Set (ValuationSubring K)) : AddSubgroup (HDiv ka K) where
  carrier := {D | ∀ V : HPlace ka K, V.1 ∉ S → D V = 0}
  zero_mem' := fun V _ => rfl
  add_mem' := by
    intro D E hD hE V hV
    rw [Finsupp.add_apply, hD V hV, hE V hV, add_zero]
  neg_mem' := by
    intro D hD V hV
    rw [Finsupp.neg_apply, hD V hV, neg_zero]

theorem apply_mul_deg_le_deg_of_nonneg (D : HDiv ka K) (hD : 0 ≤ D) (V : HPlace ka K) :
    D V * V.deg ≤ HDiv.deg D := by
  classical
  rw [Finsupp.le_def] at hD
  unfold HDiv.deg Finsupp.sum
  by_cases hV : V ∈ D.support
  · exact Finset.single_le_sum (f := fun W => D W * (W.deg : ℤ))
      (fun W _ => mul_nonneg (hD W) (Nat.cast_nonneg _)) hV
  · rw [Finsupp.notMem_support_iff.1 hV, zero_mul]
    exact Finset.sum_nonneg fun W _ => mul_nonneg (hD W) (Nat.cast_nonneg _)

theorem effective_apply_bounds_of_deg_le (hF : IsFunField ka K) (n : ℕ) (E : HDiv ka K) (h0 : 0 ≤ E)
    (hd : HDiv.deg E ≤ n) (V : HPlace ka K) : 0 ≤ E V ∧ E V ≤ n ∧ (n < V.deg → E V = 0) := by
  have h1 := apply_mul_deg_le_deg_of_nonneg E h0 V
  have h2 := (Finsupp.le_def.1 h0) V
  have h4 : (1 : ℤ) ≤ V.deg := by exact_mod_cast (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).2
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
  refine ⟨h2, by nlinarith, fun hn => ?_⟩
  have : (n : ℤ) < V.deg := by exact_mod_cast hn
  by_contra hne
  have : 1 ≤ E V := by omega
  nlinarith

theorem finite_effective_divisors_deg_le [Finite ka] (hF : IsFunField ka K) (n : ℕ) :
    {E : HDiv ka K | 0 ≤ E ∧ HDiv.deg E ≤ n}.Finite := by
  classical
  have hT := finite_places_deg_le hF n
  haveI : Finite {V : HPlace ka K | V.deg ≤ n} := hT.to_subtype
  let ρ : {E : HDiv ka K | 0 ≤ E ∧ HDiv.deg E ≤ n} → ({V : HPlace ka K | V.deg ≤ n} → Fin (n + 1)) :=
    fun E V => ⟨(E.1 V).toNat, by
      have := effective_apply_bounds_of_deg_le hF n E.1 E.2.1 E.2.2 V; omega⟩
  have hρ : Function.Injective ρ := by
    intro E E' h
    apply Subtype.ext; apply Finsupp.ext; intro V
    have a := effective_apply_bounds_of_deg_le hF n E.1 E.2.1 E.2.2 V
    have b := effective_apply_bounds_of_deg_le hF n E'.1 E'.2.1 E'.2.2 V
    by_cases hV : V.deg ≤ n
    · have := congrArg (fun r => (r ⟨V, hV⟩ : ℕ)) h
      simp only [ρ] at this
      omega
    · push_neg at hV
      rw [a.2.2 hV, b.2.2 hV]
  haveI := Finite.of_injective ρ hρ
  exact Set.toFinite _

end G
end PadicSections
