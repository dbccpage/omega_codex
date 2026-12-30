import Mathlib

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Readings

variable {S T Y Z : Type*} [CommRing S] {G : Subgroup (S ≃+* S)} [Fintype G]
  (r : T → Y → Z → Prop) (f : Y → Z → S)

open Classical in
noncomputable def twistedTrace (θ : G → T) : Matrix Y Z S :=
  of fun y x => ∑ σ, if r (θ σ) y x then σ.1 (f y x) else 0

theorem map_twistedTrace {θ θ' : G → T} {γ : G} (h : ∀ σ, θ σ = θ' (γ * σ)) :
    (twistedTrace r f θ).map γ.1 = twistedTrace r f θ' := by
  ext y x
  refine (map_sum γ.1 _ _).trans (Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun σ => ?_)
  rw [h, apply_ite γ.1, map_zero]
  rfl

theorem ncard_conjugates_le {θ θ' : G → T} {D : Subgroup G} {γ : G} (hγ : γ ∈ D)
    (h : ∀ σ, θ σ = θ' (γ * σ)) :
    ((fun δ : G => (twistedTrace r f θ).map δ.1) '' (D : Set G)).ncard ≤
      ((fun δ σ : G => θ' (δ * σ)) '' (D : Set G)).ncard := by
  refine (Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := twistedTrace r f))
  rintro _ ⟨δ, hδ, rfl⟩
  exact ⟨_, ⟨γ * δ⁻¹, D.mul_mem hγ (D.inv_mem hδ), rfl⟩,
    (map_twistedTrace r f fun σ => by simp [h, mul_assoc]).symm⟩

variable {I Q A : Type*} [DecidableEq I] [DecidableEq A] (B : Matrix Q Q S)

theorem middle_mul_apply [Fintype I] [Fintype Q] [Fintype A] (W : Matrix (I × Q × A) Z S)
    (y : I × Q × A) (x : Z) :
    ((1 : Matrix I I S) ⊗ₖ (B ⊗ₖ (1 : Matrix A A S)) * W) y x =
      ∑ q, B y.2.1 q * W (y.1, q, y.2.2) x := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem eq_of_middle_ne_zero {y x : I × Q × A}
    (h : ((1 : Matrix I I S) ⊗ₖ (B ⊗ₖ (1 : Matrix A A S))) y x ≠ 0) :
    y.1 = x.1 ∧ y.2.2 = x.2.2 :=
  ⟨by_contra fun e => h (by simp [e]), by_contra fun e => h (by simp [e])⟩

end MainClauses.AnabelianReciprocity.ProP.Bound.Readings
