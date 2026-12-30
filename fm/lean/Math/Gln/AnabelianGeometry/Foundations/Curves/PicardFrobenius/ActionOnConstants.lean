import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ModelStatements

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem kSet_pow₂ {p : ℕ} {x : Cl K} (hx : x ∈ kSet (K := K) p) (k : ℕ) :
    x ^ (p ^ k) ∈ kSet (K := K) p := by
  obtain ⟨m, hm, h⟩ := hx
  refine ⟨m, hm, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, h]

theorem closure_pow_pow_mul_eq_self_of_eq {p : ℕ} {x : Cl K} {m : ℕ} (h : x ^ (p ^ m) = x) :
    ∀ j : ℕ, x ^ (p ^ (m * j)) = x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem frobenius_on_closureConstantField (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (s : GK K) (d : ℕ)
    (hs : ∀ x ∈ kSet (K := K) p, s x = x ^ (p ^ d)) :
    ∀ x ∈ ClosureConstantField (K := K) p, s x = x ^ (p ^ d) := by
  have hle : ClosureConstantField (K := K) p ≤
      RingHom.eqLocusField (s : Cl K →+* Cl K) (iterateFrobenius (Cl K) p d) := by
    rw [ClosureConstantField, Subfield.closure_le]
    intro x hx
    show s x = iterateFrobenius (Cl K) p d x
    rw [iterateFrobenius_def]; exact hs x hx
  intro x hx
  have := hle hx
  have e : (s : Cl K →+* Cl K) x = iterateFrobenius (Cl K) p d x := this
  rw [iterateFrobenius_def] at e
  exact e

theorem inv_apply_on_kSet (p : ℕ) (s : GK K) (d : ℕ)
    (hs : ∀ x ∈ kSet (K := K) p, s x = x ^ (p ^ d)) :
    ∀ x ∈ kSet (K := K) p, s⁻¹ x ∈ kSet (K := K) p := by
  intro x hx
  obtain ⟨m, hm, h⟩ := hx
  set y := x ^ (p ^ (d * m - d)) with hy
  have hyk : y ∈ kSet (K := K) p := kSet_pow₂ ⟨m, hm, h⟩ _
  have hsy : s y = x := by
    rw [hs y hyk, hy, ← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d hm),
      mul_comm, closure_pow_pow_mul_eq_self_of_eq h]
  have : s⁻¹ x = y := by
    rw [← hsy]; exact s.symm_apply_apply y
  rw [this]; exact hyk

theorem inv_action_on_closureConstants (p : ℕ) (s : GK K) (d : ℕ)
    (hs : ∀ x ∈ kSet (K := K) p, s x = x ^ (p ^ d)) :
    ∀ x ∈ ClosureConstantField (K := K) p, s⁻¹ x ∈ ClosureConstantField (K := K) p := by
  have hle : ClosureConstantField (K := K) p ≤ (ClosureConstantField (K := K) p).comap ((s⁻¹ : GK K) : Cl K →+* Cl K) := by
    rw [ClosureConstantField, Subfield.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subfield.mem_comap]
    exact Subfield.subset_closure (inv_apply_on_kSet p s d hs x hx)
  intro x hx
  exact Subfield.mem_comap.mp (hle hx)

end G
end PadicSections

end
