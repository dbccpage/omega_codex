import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.FormalProperties
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem eulerPoly_bind_nthRoots {f : ℕ} (f0 : 0 < f) (M : Multiset ℂ) : eulerPolynomial₂ (M.bind (nthRoots f)) = expand ℂ f (eulerPolynomial₂ M) :=
  Polynomial.funext fun X => by rw [SupportCharacterSeparation.ev_eul, expand_eval, SupportCharacterSeparation.ev_eul, (SupportCharacterSeparation.ev_roots f0 M X).1]
theorem eulerPoly_zero₃ : eulerPolynomial₂ 0 = 1 := by simp [eulerPolynomial₂]
theorem eulerPoly_sum₃ {I : Type} (s : Finset I) (F : I → Multiset ℂ) : eulerPolynomial₂ (∑ i ∈ s, F i) = ∏ i ∈ s, eulerPolynomial₂ (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [eulerPoly_zero₃]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eulerPoly_add₈, ih]
theorem roots_eulerPoly (h : ∀ a ∈ M, a ≠ 0) : (eulerPolynomial₂ M).roots = M.map (·⁻¹) := by
  have e : ∀ a ∈ M, 1 - C a * X = C (-a) * (X - C a⁻¹) := fun a m => by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (h a m)]; simp; ring
  rw [eulerPolynomial₂, roots_multiset_prod, Multiset.bind_map, ← Multiset.bind_singleton]
  · exact Multiset.bind_congr fun a m => by rw [e a m, roots_C_mul _ (neg_ne_zero.2 (h a m)), roots_X_sub_C]
  · intro z
    obtain ⟨a, -, e⟩ := Multiset.mem_map.1 z
    simpa using congrArg (eval 0) e
theorem eq_of_eulerPoly_eq {M M' : Multiset ℂ} (h : ∀ a ∈ M, a ≠ 0) (h' : ∀ a ∈ M', a ≠ 0) (e : eulerPolynomial₂ M = eulerPolynomial₂ M') : M = M' :=
  Multiset.map_injective inv_injective ((roots_eulerPoly h).symm.trans (e ▸ roots_eulerPoly h'))
theorem nthRoots_nodup {f : ℕ} (f0 : 0 < f) {a : ℂ} (ha : a ≠ 0) : (nthRoots f a).Nodup :=
  nodup_roots (separable_X_pow_sub_C a (by exact_mod_cast f0.ne') ha)
theorem nthRoots_ne {f : ℕ} (f0 : 0 < f) {a : ℂ} (ha : a ≠ 0) : ∀ b ∈ nthRoots f a, b ≠ 0 := fun b hb e => by
  rw [mem_nthRoots f0, e, zero_pow f0.ne'] at hb; exact ha hb.symm
theorem nthRoots_inv {f : ℕ} (f0 : 0 < f) {a : ℂ} (ha : a ≠ 0) : nthRoots f a⁻¹ = (nthRoots f a).map (·⁻¹) := by
  refine (Multiset.Nodup.ext (nthRoots_nodup f0 (inv_ne_zero ha)) ((nthRoots_nodup f0 ha).map inv_injective)).2 fun x => ?_
  rw [mem_nthRoots f0, Multiset.mem_map]
  constructor
  · intro e; exact ⟨x⁻¹, by rw [mem_nthRoots f0, inv_pow, e, inv_inv], inv_inv x⟩
  · rintro ⟨b, hb, rfl⟩; rw [mem_nthRoots f0] at hb; rw [inv_pow, hb]
theorem nthRoots_mul {f : ℕ} (f0 : 0 < f) {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) :
    nthRoots f (a * c ^ f) = (nthRoots f a).map (· * c) := by
  refine (Multiset.Nodup.ext (nthRoots_nodup f0 (mul_ne_zero ha (pow_ne_zero _ hc)))
    ((nthRoots_nodup f0 ha).map (mul_left_injective₀ hc))).2 fun x => ?_
  rw [mem_nthRoots f0, Multiset.mem_map]
  constructor
  · intro e; exact ⟨x / c, by rw [mem_nthRoots f0, div_pow, e, mul_div_cancel_right₀ _ (pow_ne_zero _ hc)], div_mul_cancel₀ x hc⟩
  · rintro ⟨b, hb, rfl⟩; rw [mem_nthRoots f0] at hb; rw [mul_pow, hb]
theorem setOf_placeUnder_eq_placesOver₂ (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : {w | und h w = v} = ↑(ov h v) := Set.ext fun _ => mem_placesOver₆.symm
theorem eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots {h : k ≤ k'} {A : Isob k} {A' : Isob k'} {v : AutomorphicTensorProduct.Pl k} (hS : ∀ a ∈ satI A v, a ≠ 0)
    (hS' : ∀ w ∈ ov h v, ∀ a ∈ satI A' w, a ≠ 0) :
    eulerPolynomial₂ (satI A v) = ∏ᶠ w ∈ {w | und h w = v}, expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w)) ↔
      satI A v = ∑ w ∈ ov h v, (satI A' w).bind (nthRoots (fd h w)) := by
  rw [setOf_placeUnder_eq_placesOver₂, finprod_mem_coe_finset]
  rw [show ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w)) = eulerPolynomial₂ (∑ w ∈ ov h v, (satI A' w).bind (nthRoots (fd h w))) by
    rw [eulerPoly_sum₃]; exact Finset.prod_congr rfl fun w _ => (eulerPoly_bind_nthRoots (fd_pos h w) _).symm]
  refine ⟨eq_of_eulerPoly_eq hS ?_, fun e => by rw [e]⟩
  intro b hb
  obtain ⟨w, hw, hb⟩ := Multiset.mem_sum.1 hb
  obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
  exact nthRoots_ne (fd_pos h w) (hS' w hw a ha) b hb
end BaseChangeAndInduction
