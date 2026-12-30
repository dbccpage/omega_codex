import Gln.AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.Phase

noncomputable section

namespace PadicSections
namespace G
namespace SchmidtDivisorFilter

open AbsoluteGrothendieck.ClassGroupPTorsion

variable {X : Type} {τ : Equiv.Perm X} {δ : ℕ} {φ : X → ZMod δ}

theorem phi_pow (hφ : ∀ x, φ (τ x) = φ x + 1) (x : X) (i : ℕ) : φ ((τ ^ i) x) = φ x + i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]; push_cast; ring

theorem phi_symm (hφ : ∀ x, φ (τ x) = φ x + 1) (x : X) (i : ℕ) : φ ((τ ^ i).symm x) = φ x - i := by
  have := phi_pow hφ ((τ ^ i).symm x) i
  rw [Equiv.apply_symm_apply] at this
  rw [this]; ring

theorem filt_inv (hφ : ∀ x, φ (τ x) = φ x + 1) {D : X →₀ ℤ} (hD : Inv τ D) (c : ZMod δ) :
    Inv (τ ^ δ) (D.filter fun x => φ x = c) := by
  intro x
  rw [Finsupp.filter_apply, Finsupp.filter_apply, phi_pow hφ, ZMod.natCast_self, add_zero,
    invariant_perm_pow hD δ x]

theorem filt_T [NeZero δ] (hφ : ∀ x, φ (τ x) = φ x + 1) {D : X →₀ ℤ} (hD : Inv τ D) (c : ZMod δ) :
    divisorNorm τ δ (D.filter fun x => φ x = c) = D := by
  ext x
  rw [divisorNorm_apply]
  have e : ∀ i ∈ Finset.range δ, (D.filter fun x => φ x = c) ((τ ^ i).symm x) =
      if (i : ZMod δ) = φ x - c then D x else 0 := fun i _ => by
    rw [Finsupp.filter_apply, phi_symm hφ, invariant_apply_symm (invariant_perm_pow hD i)]
    congr 1
    apply propext
    constructor <;> intro h <;> linear_combination -h
  rw [Finset.sum_congr rfl e, Finset.sum_eq_single (φ x - c).val]
  · rw [ZMod.natCast_zmod_val, if_pos rfl]
  · intro i hi hne
    rw [if_neg]
    intro h
    apply hne
    rw [← h, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)]
  · intro h
    exact absurd (Finset.mem_range.2 (ZMod.val_lt _)) h

theorem degree_eq_mul_degree_filter [NeZero δ] (hφ : ∀ x, φ (τ x) = φ x + 1) {D : X →₀ ℤ} (hD : Inv τ D) (c : ZMod δ) :
    dg D = δ * dg (D.filter fun x => φ x = c) := by
  conv_lhs => rw [← filt_T hφ hD c]
  exact degree_divisorNorm τ δ _

theorem filt_inj [NeZero δ] (hφ : ∀ x, φ (τ x) = φ x + 1) {D D' : X →₀ ℤ} (hD : Inv τ D)
    (hD' : Inv τ D') (c : ZMod δ)
    (h : (D.filter fun x => φ x = c) = D'.filter fun x => φ x = c) : D = D' := by
  rw [← filt_T hφ hD c, ← filt_T hφ hD' c, h]

theorem filt_nonneg {D : X →₀ ℤ} (hD : 0 ≤ D) (c : ZMod δ) : 0 ≤ D.filter fun x => φ x = c := by
  rw [Finsupp.le_def] at hD ⊢
  intro x
  rw [Finsupp.filter_apply]
  split_ifs
  · exact hD x
  · exact le_rfl

theorem filt_two (D₁ D₂ : X →₀ ℤ) {c c' : ZMod δ} (hc : c ≠ c') :
    ((D₁.filter fun x => φ x = c) + D₂.filter fun x => φ x = c').filter (fun x => φ x = c) =
      D₁.filter fun x => φ x = c := by
  ext x
  simp only [Finsupp.filter_apply, Finsupp.add_apply]
  split_ifs with h1 h2 <;> simp_all

end SchmidtDivisorFilter
end G
end PadicSections
