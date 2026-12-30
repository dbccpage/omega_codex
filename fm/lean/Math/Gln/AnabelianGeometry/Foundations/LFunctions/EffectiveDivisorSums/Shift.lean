import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.FiniteDegree

noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorWeight

open EffectiveDivisorDegree

variable {R : Type} [CommRing R] {X : Type} (d : X → ℕ) (c : X → R)

def cp (D : X →₀ ℕ) : R := D.prod fun x e => c x ^ e

lemma divisorProduct_add (D E : X →₀ ℕ) : cp c (D + E) = cp c D * cp c E :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma divisorProduct_single (x : X) (j : ℕ) : cp c (Finsupp.single x j) = c x ^ j :=
  Finsupp.prod_single_index (pow_zero _)

def S (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ) :
    Finset (X →₀ ℕ) := (finite_setOf_finsupp_deg_eq d hd hfin n).toFinset

lemma mem_S (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ)
    (D : X →₀ ℕ) : D ∈ S d hd hfin n ↔ deg d D = n := by
  unfold S; rw [Set.Finite.mem_toFinset]; rfl

lemma shift (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ)
    (x : X) (j : ℕ) (hj : j * d x ≤ n) :
    ∑ D ∈ (S d hd hfin n).filter (fun D => j ≤ D x), cp c D
      = c x ^ j * ∑ D ∈ S d hd hfin (n - j * d x), cp c D := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun D => D - Finsupp.single x j) (fun D => D + Finsupp.single x j)
    ?_ ?_ ?_ ?_ ?_
  · intro D hD
    rw [Finset.mem_filter, mem_S] at hD
    rw [mem_S]
    have hs : Finsupp.single x j ≤ D := Finsupp.single_le_iff.mpr hD.2
    have := deg_add d (D - Finsupp.single x j) (Finsupp.single x j)
    rw [tsub_add_cancel_of_le hs, deg_single, hD.1] at this
    omega
  · intro D hD
    rw [mem_S] at hD
    rw [Finset.mem_filter, mem_S, deg_add, deg_single, hD]
    refine ⟨by omega, ?_⟩
    simp
  · intro D hD
    rw [Finset.mem_filter] at hD
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hD.2)
  · intro D _
    exact add_tsub_cancel_right D _
  · intro D hD
    rw [Finset.mem_filter] at hD
    have hs : Finsupp.single x j ≤ D := Finsupp.single_le_iff.mpr hD.2
    conv_lhs => rw [← tsub_add_cancel_of_le hs]
    rw [divisorProduct_add, divisorProduct_single, mul_comm]

end EffectiveDivisorWeight
end G
end PadicSections
