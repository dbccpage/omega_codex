import Mathlib

namespace AbsoluteGrothendieck.W71.Du
open Matrix
noncomputable section
variable {S : Type} [CommRing S] {κ L : Type} [Fintype κ] [Fintype L]

def koszulVector₂ (φ a b : κ → S) : κ → S := (φ ⬝ᵥ a) • b - (φ ⬝ᵥ b) • a

theorem dotProduct_koszulVector (z φ a b : κ → S) : z ⬝ᵥ koszulVector₂ φ a b = (φ ⬝ᵥ a) * (z ⬝ᵥ b) - (φ ⬝ᵥ b) * (z ⬝ᵥ a) := by
  simp only [koszulVector₂, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem form_dotProduct_koszulVector_eq_zero (φ a b : κ → S) : φ ⬝ᵥ koszulVector₂ φ a b = 0 := by
  rw [dotProduct_koszulVector]; ring

theorem map_koszulVector {S' : Type} [CommRing S'] (θ : S →+* S') (φ a b : κ → S) :
    θ ∘ koszulVector₂ φ a b = koszulVector₂ (θ ∘ φ) (θ ∘ a) (θ ∘ b) := by
  funext r
  simp [koszulVector₂, dotProduct]

def spansModIdeal (J : Ideal S) (M : L → κ → S) : Prop :=
  ∀ a : κ → S, ∃ α : L → S, ∀ r, a r - ∑ l, α l * M l r ∈ J

theorem mk_dotProduct_eq_sum_of_span_mod_ideal {J : Ideal S} {M : L → κ → S} {a : κ → S} {α : L → S}
    (h : ∀ r, a r - ∑ l, α l * M l r ∈ J) (z : κ → S) :
    Ideal.Quotient.mk J (z ⬝ᵥ a) = ∑ l, Ideal.Quotient.mk J (α l) * Ideal.Quotient.mk J (z ⬝ᵥ M l) := by
  simp only [← map_mul, ← map_sum]
  rw [Ideal.Quotient.eq]
  have : z ⬝ᵥ a - ∑ l, α l * (z ⬝ᵥ M l) = ∑ r, z r * (a r - ∑ l, α l * M l r) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact J.sum_mem fun r _ => J.mul_mem_left _ (h r)

theorem dotProduct_koszulVector_mem_of_span {J : Ideal S} {M : L → κ → S} (hM : spansModIdeal J M) (z φ : κ → S)
    (h : ∀ l l', z ⬝ᵥ koszulVector₂ φ (M l) (M l') ∈ J) (a b : κ → S) : z ⬝ᵥ koszulVector₂ φ a b ∈ J := by
  obtain ⟨α, hα⟩ := hM a
  obtain ⟨β, hβ⟩ := hM b
  rw [← Ideal.Quotient.eq_zero_iff_mem, dotProduct_koszulVector, map_sub, map_mul, map_mul, mk_dotProduct_eq_sum_of_span_mod_ideal hα, mk_dotProduct_eq_sum_of_span_mod_ideal hα,
    mk_dotProduct_eq_sum_of_span_mod_ideal hβ, mk_dotProduct_eq_sum_of_span_mod_ideal hβ, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (γ := L) (α := L)
      (f := fun i j => Ideal.Quotient.mk J (β i) * Ideal.Quotient.mk J (φ ⬝ᵥ M i) *
        (Ideal.Quotient.mk J (α j) * Ideal.Quotient.mk J (z ⬝ᵥ M j))), ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun l' _ => ?_
  have e := Ideal.Quotient.eq_zero_iff_mem.2 (h l l')
  rw [dotProduct_koszulVector, map_sub, map_mul, map_mul] at e
  linear_combination (Ideal.Quotient.mk J (α l) * Ideal.Quotient.mk J (β l')) * e

theorem bilinear_koszulVector_mem_of_span {J : Ideal S} {M M' : L → κ → S} (hM : spansModIdeal J M) (hM' : spansModIdeal J M') (G : Matrix κ κ S)
    (φ φ' : κ → S)
    (h : ∀ l1 l2 l3 l4, koszulVector₂ φ' (M' l3) (M' l4) ⬝ᵥ (G *ᵥ koszulVector₂ φ (M l1) (M l2)) ∈ J) (a b a' b' : κ → S) :
    koszulVector₂ φ' a' b' ⬝ᵥ (G *ᵥ koszulVector₂ φ a b) ∈ J := by
  rw [dotProduct_comm]
  refine dotProduct_koszulVector_mem_of_span hM' _ _ (fun l3 l4 => ?_) a' b'
  rw [dotProduct_comm, dotProduct_mulVec]
  refine dotProduct_koszulVector_mem_of_span hM _ _ (fun l1 l2 => ?_) a b
  rw [← dotProduct_mulVec]
  exact h l1 l2 l3 l4

theorem spansModIdeal_single [DecidableEq κ] (J : Ideal S) : spansModIdeal J (fun l : κ => (Pi.single l 1 : κ → S)) := by
  intro a
  refine ⟨a, fun r => ?_⟩
  simp [Pi.single_apply]

theorem spansModIdeal_involution {J : Ideal S} {M : L → κ → S} (hM : spansModIdeal J M) (ι : S →+* S) (hι : ∀ x, ι (ι x) = x)
    (hJ : ∀ x ∈ J, ι x ∈ J) : spansModIdeal J (fun l => ι ∘ M l) := by
  intro a
  obtain ⟨α, hα⟩ := hM (ι ∘ a)
  refine ⟨ι ∘ α, fun r => ?_⟩
  have := hJ _ (hα r)
  simpa [hι] using this

theorem bilinear_cycles_eq_zero_of_koszulVector [IsDomain S] [DecidableEq κ] (G : Matrix κ κ S) (φ φ' : κ → S) (r : κ) (hr : φ r ≠ 0)
    (hr' : φ' r ≠ 0) (h : ∀ a b a' b', koszulVector₂ φ' a' b' ⬝ᵥ (G *ᵥ koszulVector₂ φ a b) = 0) (v v' : κ → S)
    (hv : φ ⬝ᵥ v = 0) (hv' : φ' ⬝ᵥ v' = 0) : v' ⬝ᵥ (G *ᵥ v) = 0 := by
  have e := h (Pi.single r 1) v (Pi.single r 1) v'
  simp only [koszulVector₂, hv, hv', zero_smul, sub_zero, dotProduct_single, mul_one, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, mul_eq_zero, hr, hr', false_or] at e
  exact e

end
end AbsoluteGrothendieck.W71.Du
