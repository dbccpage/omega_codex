import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace MonicPolynomialRescaling

open Polynomial
open scoped Classical

variable {k : Type} [Field k] (u : ValuationSubring k)

theorem inv_mem' {r : k} (h : r ∉ u) : r⁻¹ ∈ u := (u.mem_or_inv_mem r).resolve_left h

def fct (r : k) : Polynomial u :=
  if h : r ∈ u then X - C ⟨r, h⟩ else 1 - C ⟨r⁻¹, inv_mem' u h⟩ * X

def rootScalar (r : k) : k := if r ∈ u then 1 else -r

theorem rootScalar_ne_zero (r : k) : rootScalar u r ≠ 0 := by
  unfold rootScalar; split_ifs with h
  · exact one_ne_zero
  · exact neg_ne_zero.2 (fun h0 => h (h0 ▸ u.zero_mem))

theorem X_sub_C_eq_C_mul_map_fct (r : k) : X - C r = C (rootScalar u r) * (fct u r).map u.subtype := by
  unfold rootScalar fct
  split_ifs with h
  · simp
  · have hr : r ≠ 0 := fun h0 => h (h0 ▸ u.zero_mem)
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, ValuationSubring.coe_subtype, map_neg]
    rw [mul_sub, mul_one, ← mul_assoc, neg_mul, ← C_mul, mul_inv_cancel₀ hr, C_1]
    ring

theorem prod_eq (R : Multiset k) :
    (R.map fun r => X - C r).prod = C (R.map (rootScalar u)).prod * ((R.map (fct u)).prod).map u.subtype := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, C_mul]
    rw [ih, X_sub_C_eq_C_mul_map_fct u r]
    ring

theorem res_inv {r : k} (h : r ∉ u) : IsLocalRing.residue u ⟨r⁻¹, inv_mem' u h⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.inv_mem_nonunits_iff]
  exact Or.inr h

theorem map_residue_fct (r : k) : (fct u r).map (IsLocalRing.residue u) =
    if h : r ∈ u then X - C (IsLocalRing.residue u ⟨r, h⟩) else 1 := by
  unfold fct
  split_ifs with h
  · simp
  · simp [res_inv u h]

theorem monic_map_residue_fct (r : k) : ((fct u r).map (IsLocalRing.residue u)).Monic := by
  rw [map_residue_fct]; split_ifs
  · exact monic_X_sub_C _
  · exact monic_one

theorem prod_res_monic (R : Multiset k) :
    (((R.map (fct u)).prod).map (IsLocalRing.residue u)).Monic := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  exact monic_multiset_prod_of_monic _ _ fun r _ => monic_map_residue_fct u r

theorem prod_res_eval_ne (R : Multiset k) (x : u)
    (hR : ∀ r ∈ R, ∀ h : r ∈ u, IsLocalRing.residue u ⟨r, h⟩ ≠ IsLocalRing.residue u x) :
    (((R.map (fct u)).prod).map (IsLocalRing.residue u)).eval (IsLocalRing.residue u x) ≠ 0 := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_multiset_prod, Multiset.map_map]
  rw [Ne, Multiset.prod_eq_zero_iff]
  intro hm
  obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 hm
  simp only [Function.comp_apply, map_residue_fct] at e
  split_ifs at e with h
  · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
    exact hR r hr h e.symm
  · rw [eval_one] at e; exact one_ne_zero e

theorem prod_of_mem (R : Multiset k) (hR : ∀ r ∈ R, r ∈ u) : (R.map (rootScalar u)).prod = 1 := by
  rw [Multiset.prod_eq_one]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  unfold rootScalar; rw [if_pos (hR r hr)]

theorem prod_rootScalar_ne_zero (R : Multiset k) : (R.map (rootScalar u)).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff]
  intro hm
  obtain ⟨r, -, e⟩ := Multiset.mem_map.1 hm
  exact rootScalar_ne_zero u r e

end MonicPolynomialRescaling
end G
end PadicSections
