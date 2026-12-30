import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonStatement

noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorDegree

variable {X : Type} (d : X → ℕ)

def deg (D : X →₀ ℕ) : ℕ := D.sum fun x e => e * d x

lemma deg_add (D E : X →₀ ℕ) : deg d (D + E) = deg d D + deg d E := by
  unfold deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma deg_single (x : X) (j : ℕ) : deg d (Finsupp.single x j) = j * d x := by
  unfold deg
  exact Finsupp.sum_single_index (zero_mul _)

lemma le_deg (D : X →₀ ℕ) (x : X) : D x * d x ≤ deg d D := by
  classical
  unfold deg Finsupp.sum
  by_cases hx : x ∈ D.support
  · exact Finset.single_le_sum (f := fun y => D y * d y) (fun _ _ => Nat.zero_le _) hx
  · have : D x = 0 := by simpa using hx
    rw [this, zero_mul]; exact Nat.zero_le _

lemma finite_le (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ) :
    {x : X | d x ≤ n}.Finite := by
  have : {x : X | d x ≤ n} = ⋃ k ∈ Set.Iic n, {x : X | d x = k} := by
    ext x; simp
  rw [this]
  exact (Set.finite_Iic n).biUnion fun k _ => hfin k

lemma finite_setOf_finsupp_deg_eq (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ) :
    {D : X →₀ ℕ | deg d D = n}.Finite := by
  classical
  let Y := (finite_le d hfin n).toFinset
  let M : X →₀ ℕ := ∑ x ∈ Y, Finsupp.single x n
  apply (Set.finite_Icc (0 : X →₀ ℕ) M).subset
  intro D hD
  simp only [Set.mem_ofPred_eq] at hD
  rw [Set.mem_Icc]
  refine ⟨zero_le, Finsupp.le_def.mpr fun x => ?_⟩
  have h1 := le_deg d D x
  rw [hD] at h1
  by_cases h0 : D x = 0
  · rw [h0]; exact Nat.zero_le _
  · have hxY : x ∈ Y := by
      rw [Set.Finite.mem_toFinset]
      show d x ≤ n
      exact le_trans (Nat.le_mul_of_pos_left (d x) (Nat.pos_of_ne_zero h0)) h1
    have hDn : D x ≤ n := le_trans (Nat.le_mul_of_pos_right (D x) (hd x)) h1
    have hM : M x = n := by
      simp only [M, Finsupp.finsetSum_apply, Finsupp.single_apply]
      simp [Finset.sum_ite_eq', hxY]
    rw [hM]; exact hDn

end EffectiveDivisorDegree
end G
end PadicSections
