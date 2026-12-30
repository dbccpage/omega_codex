import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.TensorDerivation

namespace PadicSections
namespace G
open TensorProduct

theorem charP_tensorProduct_field {k S F : Type} [Field k] [CommRing S] [Algebra k S]
    [Nontrivial S] [Field F] [Algebra k F] (p : ℕ) [CharP k p] : CharP (S ⊗[k] F) p := by
  have hone : (1 : S ⊗[k] F) ≠ 0 := by
    intro h0
    have hli : LinearIndependent k (fun _ : Fin 1 => (1 : F)) :=
      linearIndependent_unique_iff.2 one_ne_zero
    have := eq_zero_of_sum_tmul_eq_zero_of_linearIndependent (fun _ : Fin 1 => (1 : S)) _ hli
      (by simpa [Algebra.TensorProduct.one_def] using h0) 0
    exact one_ne_zero this
  have : Nontrivial (S ⊗[k] F) := ⟨⟨1, 0, hone⟩⟩
  have : CharP (S ⊗[k] F) p := charP_of_injective_algebraMap (algebraMap k (S ⊗[k] F)).injective p
  exact this

theorem rightTensorDerivation_jacobson_formula (hJ : JacobsonLogDerivFormula) {k S F : Type} [Field k] [CommRing S] [Algebra k S]
    [Nontrivial S] [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime] [CharP k p]
    (DF : Derivation k F F) (hDp : ∀ f, (⇑DF)^[p] f = 0) {g : ℕ} (φ : Fin g → F)
    {ι : Type} [Fintype ι] (σ : ι → S) (gb : ι → F) (cc : Fin g → S)
    (hσ : ∀ r, IsNilpotent (σ r))
    (hid : -(∑ r, σ r ⊗ₜ[k] DF (gb r)) =
      (∑ i, cc i ⊗ₜ[k] φ i) - ∑ r, ∑ i, (σ r * cc i) ⊗ₜ[k] (gb r * φ i)) :
    (⇑(rightTensorDerivation (S := S) DF))^[p - 1] (∑ i, cc i ⊗ₜ[k] φ i) = -(∑ i, cc i ⊗ₜ[k] φ i) ^ p := by
  have : CharP (S ⊗[k] F) p := charP_tensorProduct_field p
  set DA := rightTensorDerivation (S := S) DF with hDAdef
  have hadd : ∀ (n : ℕ) (x y : S ⊗[k] F), (⇑DA)^[n] (x + y) = (⇑DA)^[n] x + (⇑DA)^[n] y := by
    intro n; induction n with
    | zero => intro x y; rfl
    | succ n ih => intro x y; rw [Function.iterate_succ_apply', ih, map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hDAp : ∀ x : S ⊗[k] F, (⇑DA)^[p] x = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact Function.iterate_fixed (map_zero DA) p
    | tmul s f => rw [rightTensorDerivation_iterate_tmul, hDp, tmul_zero]
    | add x y hx hy => rw [hadd, hx, hy, add_zero]
  set gA : S ⊗[k] F := 1 - ∑ r, σ r ⊗ₜ[k] gb r with hgA
  have hnil : IsNilpotent (∑ r, σ r ⊗ₜ[k] gb r) := by
    refine isNilpotent_sum fun r _ => ?_
    obtain ⟨n, hn⟩ := hσ r
    exact ⟨n, by rw [Algebra.TensorProduct.tmul_pow, hn, zero_tmul]⟩
  have hu : IsUnit gA := hnil.isUnit_one_sub
  set h : S ⊗[k] F := ∑ i, cc i ⊗ₜ[k] φ i with hh
  have e1 : DA gA = -∑ r, σ r ⊗ₜ[k] DF (gb r) := by
    rw [hgA, map_sub, Derivation.map_one_eq_zero, zero_sub, map_sum]
    rfl
  have e2 : gA * h = h - ∑ r, ∑ i, (σ r * cc i) ⊗ₜ[k] (gb r * φ i) := by
    rw [hgA, sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hh, Finset.mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  have key : DA gA = gA * h := by rw [e1, e2, hid]
  have hJ' := hJ (S ⊗[k] F) p DA hDAp hu.unit
  have hval : DA (hu.unit : S ⊗[k] F) * ((hu.unit⁻¹ : (S ⊗[k] F)ˣ) : S ⊗[k] F) = h := by
    rw [hu.unit_spec, key, mul_comm gA h, mul_assoc, hu.mul_val_inv, mul_one]
  rw [← hval]; exact hJ'
end G
end PadicSections
