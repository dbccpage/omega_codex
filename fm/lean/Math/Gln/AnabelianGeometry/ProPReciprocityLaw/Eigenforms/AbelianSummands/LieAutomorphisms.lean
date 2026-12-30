import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Linear

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands.Lie
open Matrix ProP.Count

variable {k : Type} [Field k] {r : ℕ}

def ad (A : Mat r k) : Module.End k (Mat r k) := LinearMap.mulLeft k A - LinearMap.mulRight k A

theorem ad_apply (A X : Mat r k) : ad A X = A * X - X * A := rfl

theorem trace_ad (A X : Mat r k) : (ad A X).trace = 0 := by
  rw [ad_apply, trace_sub, trace_mul_comm, sub_self]

theorem sum_single_mul_single (B : Mat r k) :
    ∑ x : Fin r × Fin r, single x.1 x.2 (1 : k) * B * single x.2 x.1 (1 : k) = B.trace • 1 := by
  ext a b
  simp [Fintype.sum_prod_type, Matrix.sum_apply, single_apply, ite_and, one_apply, trace]

theorem trace_mulLeftRight (A B : Mat r k) :
    LinearMap.trace k _ (LinearMap.mulLeftRight k (A, B)) = A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace k (stdBasis k (Fin r) (Fin r)), trace, trace, trace, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [diag_apply, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis, mul_apply, single_apply, ite_and]

theorem killingForm_eq_trace_ad_mul_ad (A B : Mat r k) :
    LinearMap.trace k _ (ad A * ad B) = 2 * r * (A * B).trace - 2 * A.trace * B.trace := by
  have : ad A * ad B = LinearMap.mulLeftRight k (A * B, 1) + LinearMap.mulLeftRight k (1, B * A) -
      LinearMap.mulLeftRight k (A, B) - LinearMap.mulLeftRight k (B, A) := LinearMap.ext fun X => by
    simp only [Module.End.mul_apply, ad_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.mulLeftRight_apply]
    noncomm_ring
  simp only [this, map_sub, map_add, trace_mulLeftRight, trace_one, Fintype.card_fin, trace_mul_comm B]
  ring

structure IsAutomorphism (φ : Mat r k ≃ₗ[k] Mat r k) : Prop where
  map_ad : ∀ A B, φ (ad A B) = ad (φ A) (φ B)
  trace_map : ∀ A, (φ A).trace = A.trace

variable [CharZero k]

theorem idempotent_mul_mul {π : Mat r k} (idem : π * π = π) (one : π.trace = 1) (Y : Mat r k) :
    π * Y * π = (Y * π).trace • π := by
  obtain ⟨A, B, rfl, -⟩ := Relations.exists_splitting (r := 1) idem
    (by exact_mod_cast (Relations.trace_eq_rank idem).symm.trans one)
  have scalar (Z : Mat 1 k) : Z = Z.trace • 1 := by
    ext a b
    simp [trace, Subsingleton.elim a 0, Subsingleton.elim b 0]
  rw [← Matrix.mul_assoc Y, trace_mul_cycle]
  simpa [Matrix.mul_assoc] using congr(A * $(scalar (B * Y * A)) * B)

theorem mul_idempotent {π : Mat r k} (idem : π * π = π) (one : π.trace = 1) (Y : Mat r k) :
    Y * π = (Y * π).trace • π + (2⁻¹ : k) • (ad π (ad π Y) - ad π Y) := by
  rw [← idempotent_mul_mul idem one]
  simp only [ad_apply, mul_sub, sub_mul, ← mul_assoc π, mul_assoc Y, idem]
  module

theorem mul_mul_idempotent {π : Mat r k} (idem : π * π = π) (one : π.trace = 1) (A Y : Mat r k) :
    A * Y * π = ad A (Y * π) * π + (A * π).trace • (Y * π) := by
  rw [← mul_smul_comm, ← idempotent_mul_mul idem one]
  simp only [ad_apply, sub_mul, mul_assoc, idem, sub_add_cancel]

theorem idempotent_of_ad {h : Mat r k} {s : k} (hs : r * s = 1) (ne : s ≠ 1) (zero : h.trace = 0)
    (length : (h ^ 2).trace = 1 - s) (cube : ∀ Y, ad h (ad h (ad h Y)) = ad h Y) :
    IsIdempotentElem (s • 1 + h) ∨ IsIdempotentElem (s • 1 - h) := by
  have expand (E E' : Mat r k) : h ^ 3 * (E * h * E') + 3 • (h * (E * h ^ 3 * E')) + E * h ^ 2 * E' =
      h * (E * h * E') + 3 • (h ^ 2 * (E * h ^ 2 * E')) + E * h ^ 4 * E' := by
    rw [← sub_eq_zero, ← sub_eq_zero.2 congr($(cube E) * h * E')]
    simp only [ad_apply]
    noncomm_ring
  have quadratic := Finset.sum_congr (s₁ := .univ) rfl fun (x : Fin r × Fin r) _ =>
    expand (single x.1 x.2 1) (single x.2 x.1 1)
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, sum_single_mul_single, zero, length,
    mul_smul_comm, mul_one, zero_smul, mul_zero, zero_add] at quadratic
  have first := congr(trace $quadratic)
  have second := congr(trace ($quadratic * h ^ 2))
  simp only [add_mul, smul_mul_assoc, one_mul, ← pow_succ', ← pow_add, Nat.reduceAdd, trace_add, trace_smul,
    trace_one, zero, length, Fintype.card_fin] at first second
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at first second
  generalize (h ^ 3).trace = a, (h ^ 4).trace = b at quadratic first second
  obtain rfl : b = 1 - s - 3 * s * (1 - s) ^ 2 := by linear_combination -s * first + (1 - s - b) * hs
  have square : a ^ 2 = ((1 - s) * (1 - 2 * s)) ^ 2 := by linear_combination second / 3
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 square).imp ?_ ?_ <;> rintro rfl <;>
    refine smul_right_injective _ (mul_ne_zero three_ne_zero (sub_ne_zero.2 ne.symm)) ?_ <;>
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq h] <;>
    linear_combination (norm := module) -quadratic

variable [NeZero r]

theorem eq_of_ad_eq {A B : Mat r k} (traces : A.trace = B.trace) (h : ∀ X, ad A X = ad B X) : A = B := by
  have key (A : Mat r k) : ∑ x : Fin r × Fin r, ad A (single x.1 x.2 1) * single x.2 x.1 (1 : k) =
      (r : k) • A - A.trace • 1 := by
    have := sum_single_mul_single (1 : Mat r k)
    simp only [mul_one, trace_one, Fintype.card_fin] at this
    simp only [ad_apply, sub_mul, Finset.sum_sub_distrib, sum_single_mul_single]
    simp only [mul_assoc, ← Finset.mul_sum, this, mul_smul_comm, mul_one]
  have := key A
  simp only [h, key, traces, sub_left_inj] at this
  exact smul_right_injective _ (NeZero.ne (r : k)) this.symm

variable (k r) in
def chevalley : Mat r k ≃ₗ[k] Mat r k :=
  .ofInvolutive (((2 * (r : k)⁻¹) • traceLinearMap (Fin r) k k).smulRight 1 -
      (transposeLinearEquiv (Fin r) (Fin r) k k).toLinearMap) fun X => by
    have := NeZero.ne (r : k)
    change (2 * (r : k)⁻¹ * ((2 * (r : k)⁻¹ * X.trace) • 1 - Xᵀ).trace) • 1 -
      ((2 * (r : k)⁻¹ * X.trace) • 1 - Xᵀ)ᵀ = X
    simp only [trace_sub, trace_smul, trace_one, Fintype.card_fin, trace_transpose, transpose_sub, transpose_smul,
      transpose_one, transpose_transpose, smul_eq_mul]
    match_scalars <;> grind

theorem chevalley_apply (X : Mat r k) : chevalley k r X = (2 * (r : k)⁻¹ * X.trace) • 1 - Xᵀ := rfl

theorem chevalley_conj {u : Mat r k} (hu : IsUnit u) (X : Mat r k) :
    chevalley k r (u⁻¹ᵀ * X * u⁻¹ᵀ⁻¹) = u * chevalley k r X * u⁻¹ := by
  have := hu.invertible
  rw [chevalley_apply, trace_conj (by simpa), chevalley_apply, ← transpose_nonsing_inv]
  simp [mul_sub, sub_mul, mul_assoc]

namespace IsAutomorphism
variable {φ : Mat r k ≃ₗ[k] Mat r k} (h : IsAutomorphism φ)
include h

theorem map_one : φ 1 = 1 :=
  eq_of_ad_eq (h.trace_map 1) (φ.surjective.forall.2 fun X => by rw [← h.map_ad]; simp [ad_apply])

theorem trace_mul (A B : Mat r k) : (φ A * φ B).trace = (A * B).trace := by
  have conj : φ.conj (ad A * ad B) = ad (φ A) * ad (φ B) := LinearMap.ext fun X => by simp [h.map_ad]
  have := LinearMap.trace_conj' (ad A * ad B) φ
  simpa [conj, killingForm_eq_trace_ad_mul_ad, h.trace_map, NeZero.ne r] using this

theorem comp_chevalley : IsAutomorphism ((chevalley k r).trans φ) where
  map_ad A B := by
    simp only [LinearEquiv.trans_apply, ← h.map_ad, chevalley_apply, trace_ad]
    refine congrArg φ ?_
    simp only [ad_apply, transpose_sub, transpose_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one]
    module
  trace_map A := by
    have := NeZero.ne (r : k)
    rw [LinearEquiv.trans_apply, h.trace_map, chevalley_apply, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      trace_transpose, smul_eq_mul]
    grind

theorem exists_conj {π : Mat r k} (idem : π * π = π) (one : π.trace = 1) (idem' : φ π * φ π = φ π) :
    ∃ u : Mat r k, IsUnit u ∧ ∀ X, φ X = u * X * u⁻¹ := by
  have one' := (h.trace_map π).trans one
  have right (Y) : φ (Y * π) = φ Y * φ π := by
    rw [mul_idempotent idem one, mul_idempotent idem' one']
    simp only [map_add, map_sub, map_smul, h.map_ad, h.trace_mul]
  have left (A Y) : φ (A * Y) * φ π = φ A * (φ Y * φ π) := by
    rw [← right, ← mul_assoc, mul_mul_idempotent idem one, mul_mul_idempotent idem' one']
    simp only [map_add, map_smul, right, h.map_ad, h.trace_mul]
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one'.trans_ne one_ne_zero)
  have mul (A B) : φ (A * B) = φ A * φ B := by
    have eq : ∀ Y, φ (A * B) * (Y * φ π) = φ A * φ B * (Y * φ π) :=
      φ.surjective.forall.2 fun Y => by simp only [mul_assoc, ← left]
    generalize φ (A * B) = U, φ A * φ B = V at eq
    ext a b
    refine mul_right_cancel₀ hc ?_
    simpa [mul_apply, single_apply, ite_and] using congr($(eq (single b c 1)) a c)
  obtain ⟨e, he⟩ := (LinearMap.toMatrixAlgEquiv'.trans
    ((AlgEquiv.ofLinearEquiv φ h.map_one mul).trans toLinAlgEquiv')).eq_linearEquivConjAlgEquiv
  have inverse : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    simp [← LinearMap.toMatrix'_comp]
  refine ⟨_, .of_mul_eq_one _ inverse, fun X => ?_⟩
  have : toLin' (φ (LinearMap.toMatrix' (toLin' X))) = e.toLinearMap ∘ₗ toLin' X ∘ₗ e.symm.toLinearMap :=
    congr($he (toLin' X))
  simpa [inv_eq_right_inv inverse, LinearMap.toMatrix'_comp, mul_assoc] using congr(LinearMap.toMatrix' $this)

theorem jacobson_exists_conj_or_chevalley (hr : r ≠ 1) : (∃ u : Mat r k, IsUnit u ∧ ∀ X, φ X = u * X * u⁻¹) ∨
    ∃ u : Mat r k, IsUnit u ∧ ∀ X, φ (chevalley k r X) = u * X * u⁻¹ := by
  obtain ⟨π, idem, one, symm⟩ : ∃ π : Mat r k, π * π = π ∧ π.trace = 1 ∧ πᵀ = π := ⟨single 0 0 1, by simp⟩
  have ne := NeZero.ne (r : k)
  have shift (Y) : ad (π - (r : k)⁻¹ • 1) Y = ad π Y := by simp [ad_apply, mul_sub, sub_mul]
  refine (idempotent_of_ad (h := φ (π - (r : k)⁻¹ • 1)) (mul_inv_cancel₀ ne) (by simpa) ?_ ?_
    (φ.surjective.forall.2 fun Y => ?_)).imp (fun e => h.exists_conj idem one ?_)
    fun e => h.comp_chevalley.exists_conj idem one ?_
  · rw [h.trace_map]
    simp [one, ne]
  · rw [sq, h.trace_mul]
    simp [mul_sub, sub_mul, idem, one, ne]
  · simp only [← h.map_ad, shift]
    refine congrArg φ ?_
    simp only [ad_apply, mul_sub, sub_mul, ← mul_assoc π, mul_assoc _ π π, idem]
    abel
  · simpa [h.map_one] using e.eq
  · have : (chevalley k r).trans φ π = (r : k)⁻¹ • 1 - φ (π - (r : k)⁻¹ • 1) := by
      simp only [LinearEquiv.trans_apply, chevalley_apply, one, symm, map_sub, map_smul, h.map_one]
      module
    rw [this, e.eq]

end IsAutomorphism
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands.Lie
