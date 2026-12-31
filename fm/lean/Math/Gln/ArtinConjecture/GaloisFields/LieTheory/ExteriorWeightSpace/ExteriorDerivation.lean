import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ExteriorPowerWeights
open exteriorPower Finset

section Der
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def slot (n : ℕ) (i : Fin n) (A : M →ₗ[ℂ] M) : (j : Fin n) → M →ₗ[ℂ] M :=
  Function.update (fun _ => LinearMap.id) i A

theorem slot_apply_eq (n : ℕ) (i : Fin n) (A : M →ₗ[ℂ] M) (X : Fin n → M) :
    (fun j => slot n i A j (X j)) = Function.update X i (A (X i)) := by
  funext j
  by_cases h : j = i
  · subst h; simp [slot]
  · simp [slot, Function.update_of_ne h]

def exteriorDerivationMultilinear (n : ℕ) (A : M →ₗ[ℂ] M) : MultilinearMap ℂ (fun _ : Fin n => M) (⋀[ℂ]^n M) :=
  ∑ i : Fin n, (ιMulti ℂ n).toMultilinearMap.compLinearMap (slot n i A)

theorem exteriorDerivationMultilinear_apply (n : ℕ) (A : M →ₗ[ℂ] M) (X : Fin n → M) :
    exteriorDerivationMultilinear n A X = ∑ i, ιMulti ℂ n (Function.update X i (A (X i))) := by
  simp only [exteriorDerivationMultilinear, _root_.sum_apply, MultilinearMap.compLinearMap_apply,
    AlternatingMap.coe_multilinearMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slot_apply_eq]

def derivationAlternatingMap (n : ℕ) (A : M →ₗ[ℂ] M) : M [⋀^Fin n]→ₗ[ℂ] ⋀[ℂ]^n M :=
  { exteriorDerivationMultilinear n A with
    map_eq_zero_of_eq' := by
      intro X a b hab hne
      change exteriorDerivationMultilinear n A X = 0
      rw [exteriorDerivationMultilinear_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
          ιMulti ℂ n (Function.update X i (A (X i))) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hib : i ≠ b := (Finset.mem_erase.1 hi).1
        have hia : i ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        apply AlternatingMap.map_eq_zero_of_eq _ _ (i := a) (j := b) _ hne
        rw [Function.update_of_ne hia.symm, Function.update_of_ne hib.symm, hab]
      rw [hrest, add_zero]
      have hsw : Function.update X b (A (X b)) = Function.update X a (A (X a)) ∘ Equiv.swap a b := by
        funext k
        simp only [Function.comp_apply]
        by_cases hka : k = a
        · subst hka
          rw [Equiv.swap_apply_left, Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne), hab]
        · by_cases hkb : k = b
          · subst hkb
            rw [Equiv.swap_apply_right, Function.update_self, Function.update_self, hab]
          · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Function.update_of_ne hka, Function.update_of_ne hkb]
      rw [hsw, AlternatingMap.map_swap _ _ hne, add_neg_cancel] }

def der (n : ℕ) (A : M →ₗ[ℂ] M) : ⋀[ℂ]^n M →ₗ[ℂ] ⋀[ℂ]^n M :=
  alternatingMapLinearEquiv (derivationAlternatingMap n A)

theorem der_ιMulti (n : ℕ) (A : M →ₗ[ℂ] M) (X : Fin n → M) :
    der n A (ιMulti ℂ n X) = ∑ i, ιMulti ℂ n (Function.update X i (A (X i))) := by
  rw [der, alternatingMapLinearEquiv_apply_ιMulti]
  exact exteriorDerivationMultilinear_apply n A X

theorem der_add (n : ℕ) (A A' : M →ₗ[ℂ] M) : der n (A + A') = der n A + der n A' := by
  apply exteriorPower.linearMap_ext
  refine AlternatingMap.ext fun X => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, der_ιMulti,
    AlternatingMap.map_update_add, Finset.sum_add_distrib]

theorem der_smul (n : ℕ) (c : ℂ) (A : M →ₗ[ℂ] M) : der n (c • A) = c • der n A := by
  apply exteriorPower.linearMap_ext
  refine AlternatingMap.ext fun X => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, der_ιMulti,
    AlternatingMap.map_update_smul, Finset.smul_sum]

theorem der_sub (n : ℕ) (A A' : M →ₗ[ℂ] M) : der n (A - A') = der n A - der n A' := by
  apply exteriorPower.linearMap_ext
  refine AlternatingMap.ext fun X => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, der_ιMulti,
    AlternatingMap.map_update_sub, Finset.sum_sub_distrib]

theorem der_zero (n : ℕ) : der n (0 : M →ₗ[ℂ] M) = 0 := by
  have := der_smul (M := M) n 0 0
  simpa using this

theorem der_der (n : ℕ) (A A' : M →ₗ[ℂ] M) (X : Fin n → M) :
    der n A (der n A' (ιMulti ℂ n X)) =
      ∑ i, ιMulti ℂ n (Function.update X i (A (A' (X i)))) +
      ∑ i, ∑ k ∈ Finset.univ.erase i,
        ιMulti ℂ n (Function.update (Function.update X i (A' (X i))) k (A (X k))) := by
  rw [der_ιMulti, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [der_ιMulti, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · rw [Function.update_idem, Function.update_self]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.1 hk).1]

theorem der_comm (n : ℕ) (A A' : M →ₗ[ℂ] M) :
    der n (A ∘ₗ A' - A' ∘ₗ A) = der n A ∘ₗ der n A' - der n A' ∘ₗ der n A := by
  apply exteriorPower.linearMap_ext
  refine AlternatingMap.ext fun X => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [der_der, der_der, der_ιMulti]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlternatingMap.map_update_sub, Finset.sum_sub_distrib]
  have hsym : ∑ i, ∑ k ∈ Finset.univ.erase i,
        ιMulti ℂ n (Function.update (Function.update X i (A' (X i))) k (A (X k))) =
      ∑ i, ∑ k ∈ Finset.univ.erase i,
        ιMulti ℂ n (Function.update (Function.update X i (A (X i))) k (A' (X k))) := by
    have h1 : ∀ (F : Fin n → Fin n → ⋀[ℂ]^n M), ∑ i, ∑ k ∈ Finset.univ.erase i, F i k =
        ∑ i, ∑ k, if k = i then 0 else F i k := by
      intro F
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
      exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_erase.1 hk).1]
    rw [h1, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : i = k
    · simp [hik]
    · rw [if_neg hik, if_neg (Ne.symm hik), Function.update_comm hik]
  rw [hsym]
  abel

theorem map_der (n : ℕ) (g A A' : M →ₗ[ℂ] M) (h : g ∘ₗ A = A' ∘ₗ g) :
    exteriorPower.map n g ∘ₗ der n A = der n A' ∘ₗ exteriorPower.map n g := by
  apply exteriorPower.linearMap_ext
  refine AlternatingMap.ext fun X => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, der_ιMulti, map_sum,
    exteriorPower.map_apply_ιMulti]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_update]
  congr 2
  simp only [Function.comp_apply]
  exact LinearMap.congr_fun h (X i)

end Der
end ArtinGaloisProofs.ExteriorPowerWeights
