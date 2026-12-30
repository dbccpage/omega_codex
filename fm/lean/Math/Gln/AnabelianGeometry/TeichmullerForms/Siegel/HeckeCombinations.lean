import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Family

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable {R : Type} [CommRing R] {ψ : ℚ_[p] → R} {θ θ' θ'' : (n ⊕ n → ℚ_[p]) → R}

variable (ψ) in
def IsCyclotomicModule (N : AddSubmonoid R) : Prop := ∀ t, ∀ f ∈ N, ψ t * f ∈ N

variable (ψ θ θ') in
def Combines : Prop :=
  ∃ c : ℕ, ∀ N, IsCyclotomicModule ψ N → ∀ k : ℕ,
    (∀ w, ‖w‖ ≤ p ^ (k + c) → θ w ∈ N) → ∀ y, ‖y‖ ≤ p ^ k → θ' y ∈ N

variable (ψ θ θ') in
structure IsLinearTranslate : Prop where
  family : IsThetaFamily ψ θ'
  combines : Combines ψ θ θ'
  recover : ∀ N, IsCyclotomicModule ψ N → (∀ (j : ℕ) (f : R), p ^ j * f ∈ N → f ∈ N) →
    (∀ w, θ' w ∈ N) → ∀ y, θ y ∈ N

namespace Combines

omit [DecidableEq n] in
theorem mem (h : Combines ψ θ θ') {N} (hN : IsCyclotomicModule ψ N) (hθ : ∀ w, θ w ∈ N) (y) : θ' y ∈ N :=
  let ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖y‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  h.choose_spec N hN k (fun w _ => hθ w) y hk.le

theorem norm_natCast_le (j k : ℕ) : ‖(j : ℚ_[p])‖ ≤ p ^ k :=
  (IsUltrametricDist.norm_natCast_le_one _ j).trans (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos))

theorem norm_mul_prime_le {x : ℚ_[p]} {k : ℕ} (h : ‖x‖ ≤ p ^ k) : ‖p * x‖ ≤ p ^ (k + 1) := by
  rw [norm_mul, pow_succ']
  exact mul_le_mul ((norm_natCast_le p 1).trans (pow_one _).le) h (norm_nonneg _) (by positivity)

theorem norm_add_div_le {x : ℚ_[p]} {k : ℕ} (h : ‖x‖ ≤ p ^ k) (j : ℕ) : ‖(x + j) / p‖ ≤ p ^ (k + 1) := by
  rw [norm_div, Padic.norm_p, div_inv_eq_mul, pow_succ]
  gcongr
  exact (Padic.nonarchimedean _ _).trans (max_le h (norm_natCast_le j k))

protected theorem descend : Combines ψ θ (descend ψ θ) := by
  refine ⟨1, fun N hN k h y hy => hN _ _ (sum_mem fun j _ => hN _ _ (h _ ?_))⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hy ⊢
  rintro (i | i)
  · exact norm_mul_prime_le (hy _)
  · rw [Sum.elim_inr, Pi.neg_apply, norm_neg, sub_eq_neg_add]
    exact norm_add_div_le ((norm_neg _).trans_le (hy _)) _

protected theorem ascend : Combines ψ θ (ascend ψ θ) := by
  refine ⟨1, fun N hN k h y hy => hN _ _ (sum_mem fun j _ => hN _ _ (hN _ _ (h _ ?_)))⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hy ⊢
  rintro (i | i)
  · exact norm_add_div_le (hy _) _
  · rw [Sum.elim_inr, Pi.neg_apply, neg_neg]
    exact norm_mul_prime_le (hy _)

omit [DecidableEq n] in
theorem comp_act (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : Combines ψ θ (θ ∘ act u) := by
  refine ⟨0, fun N _ k h y hy => h _ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hy ⊢
  refine fun i => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (u i j).2).trans (hy j)

omit [DecidableEq n] in
theorem trans (h : Combines ψ θ θ') (h' : Combines ψ θ' θ'') : Combines ψ θ θ'' :=
  let ⟨c, h⟩ := h
  let ⟨c', h'⟩ := h'
  ⟨c' + c, fun N hN k hθ => h' N hN k (h N hN _ (by rwa [add_assoc]))⟩

end Combines

namespace IsLinearTranslate

omit [DecidableEq n] in
theorem refl (h : IsThetaFamily ψ θ) : IsLinearTranslate ψ θ θ := ⟨h, ⟨0, fun _ _ _ => id⟩, fun _ _ _ => id⟩

theorem comp_act (h : IsLinearTranslate ψ θ θ') {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (hu : IsSimilitude 1 u) :
    IsLinearTranslate ψ θ (θ' ∘ act u) :=
  have onto : Function.Surjective (act u) :=
    mulVec_surjective_iff_isUnit.2 (hu.isUnit.map (PadicInt.Coe.ringHom (p := p)).mapMatrix)
  ⟨h.family.comp_act hu, h.combines.trans (.comp_act u), fun N hN hp hθ => h.recover N hN hp (onto.forall.2 hθ)⟩

variable [IsDomain R] [Algebra ℚ R] [Countable R]

theorem iterate_descend (h : IsLinearTranslate ψ θ θ') (k : ℕ) : IsLinearTranslate ψ θ ((descend ψ)^[k] θ') := by
  obtain ⟨x, hx⟩ := exists_injective_complex R
  induction k generalizing θ' with
  | zero => exact h
  | succ k ih =>
    refine ih ⟨h.family.descend, h.combines.trans .descend, fun N hN hp hθ =>
      h.recover N hN hp fun w => hp (Fintype.card n) _ ?_⟩
    have := (h.family x).ascend_descend w
    rw [← comp_descend, ← comp_ascend] at this
    rw [← hx (a₁ := ascend ψ (descend ψ θ') w) (a₂ := p ^ Fintype.card n * θ' w) (by simpa using this)]
    exact Combines.ascend.mem hN hθ w

theorem iterate_ascend (h : IsLinearTranslate ψ θ θ') (k : ℕ) : IsLinearTranslate ψ θ ((ascend ψ)^[k] θ') := by
  obtain ⟨x, hx⟩ := exists_injective_complex R
  induction k generalizing θ' with
  | zero => exact h
  | succ k ih =>
    refine ih ⟨h.family.ascend, h.combines.trans .ascend, fun N hN hp hθ =>
      h.recover N hN hp fun w => hp (Fintype.card n) _ ?_⟩
    have := (h.family x).descend_ascend w
    rw [← comp_ascend, ← comp_descend] at this
    rw [← hx (a₁ := descend ψ (ascend ψ θ') w) (a₂ := p ^ Fintype.card n * θ' w) (by simpa using this)]
    exact Combines.descend.mem hN hθ w

end IsLinearTranslate

end MainClauses.AnabelianReciprocity.Forms.Siegel
