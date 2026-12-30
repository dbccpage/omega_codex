import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.BasisCoefficients
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.VandermondeAlternant
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace L
theorem act_variable (w : CoordinatePermutations n) (i) : (gl n).act w (tv i) = tv (w i) := (act_monomial₂ (y := gl n) w _).trans (congrArg tm (funext fun j => show Pi.single (M := fun _ => ℤ) i 1 (w.symm j) = _ by simp [Pi.single_apply, Equiv.symm_apply_eq]))
theorem coeff_variable (i j : Fin n) : (tv i).coeff (e1 j) = if i = j then 1 else 0 := by
  rw [tv, coeff_monomial_weight]; exact if_congr ⟨fun e => by_contra fun q => by simpa [e1, q] using congrFun e i, fun e => e ▸ rfl⟩ rfl rfl
theorem variable_sub_ne_zero {i j : Fin n} (h : i ≠ j) : tv i - tv j ≠ 0 := fun e => by simpa [coeff_variable, h] using congrArg (·.coeff (e1 j)) (sub_eq_zero.1 e)
theorem box : ∃ S : Finset (WeightLattice n), ∀ (V : Submodule (gl n).R0 (WeightLaurentPolynomials n)) a, (∀ ν ∈ S, tm (a + ν) ∈ V) → ∀ f, f ∈ V := by
  let : MulSemiringAction (gl n).W (WeightLaurentPolynomials n) := { smul w f := (gl n).act w f, one_smul := act_one, mul_smul a b f := ((gl n).act_act a b f).symm, smul_zero w := map_zero _, smul_add w := map_add _, smul_one w := map_one _, smul_mul w := map_mul _ }
  have : Algebra.IsInvariant (gl n).R0 (WeightLaurentPolynomials n) (gl n).W := ⟨fun f h => ⟨⟨f, (gl n).mem_invariants_iff.2 h⟩, rfl⟩⟩
  have := Algebra.IsInvariant.isIntegral (gl n).R0 (WeightLaurentPolynomials n) (gl n).W
  have : AddMonoid.FG (WeightLattice n) := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℤ (gl n).R0 (WeightLaurentPolynomials n)
  obtain ⟨T, e⟩ := (Algebra.IsIntegral.finite (R := (gl n).R0) (A := WeightLaurentPolynomials n)).1
  refine ⟨T.biUnion (·.coeff.support), fun V a h f => ?_⟩
  have : tm (-a) * f ∈ V.comap (LinearMap.mulLeft _ (tm a)) := (e.ge.trans (Submodule.span_le.2 fun g m => by
    rw [eq_sum_coeff_smul_monomial₂ g]; exact sum_mem fun ν x => zsmul_mem (Submodule.mem_comap.2 (show tm a * tm ν ∈ V from monomial_add_weight a ν ▸ h ν (Finset.mem_biUnion.2 ⟨g, m, x⟩))) _)) trivial
  simpa [← mul_assoc, ← monomial_add_weight, monomial_zero_weight] using this
variable {Q : Type} [CommRing Q] (σ c : WeightLaurentPolynomials n →+* Q)
def PermutationElement₃ (w : CoordinatePermutations n) : Q := ∏ i, ∏ j ∈ Finset.Ioi i, (σ (tv i) - c (tv (w j)))
variable {σ c}
theorem eig {w : CoordinatePermutations n} {e : Q} (h : ∀ i, σ (tv i) * e = c (tv (w i)) * e) : ∀ g, σ g * e = c ((gl n).act w g) * e :=
  laurent_induction (xn_ind (by simp [monomial_zero_weight]) fun a i q => ⟨by rw [monomial_add_weight, map_mul, map_mul, map_mul, show tm (e1 i) = tv i from rfl, act_variable]; linear_combination σ (tm a) * h i + c (tv (w i)) * q, by
    have u : tm (-e1 i) * tv i = 1 := by rw [tv, ← monomial_add_weight]; exact congrArg tm (neg_add_cancel _)
    have v := congrArg (fun f => c ((gl n).act w f)) u; have u := congrArg σ u
    simp only [map_mul, map_one, act_variable] at u v
    rw [sub_eq_add_neg, monomial_add_weight, map_mul, map_mul, map_mul]
    linear_combination σ (tm (-e1 i)) * q - c ((gl n).act w (tm a)) * (σ (tm (-e1 i)) * c ((gl n).act w (tm (-e1 i))) * h i + σ (tm (-e1 i)) * e * v - c ((gl n).act w (tm (-e1 i))) * e * u)⟩)
    (fun f g p q => by simp only [map_add, add_mul, p, q]) fun r f p => by simp only [map_zsmul, smul_mul_assoc, p]
theorem pe {ι : Type} {x y : ι → Q} {e : Q} (S : Finset ι) (h : ∀ i, x i * e = y i * e) : (∏ i ∈ S, x i) * e = (∏ i ∈ S, y i) * e :=
  S.induction_on (by simp) fun i S m q => by rw [Finset.prod_insert m, Finset.prod_insert m]; linear_combination x i * q + (∏ i ∈ S, y i) * h i
theorem Pw_mul_eq_ite_sign_smul {v : CoordinatePermutations n} {e : Q} (h : ∀ i, σ (tv i) * e = c (tv (v i)) * e) (w) : PermutationElement₃ σ c w * e = if w = v then (v.sign : ℤ) • c (van n) * e else 0 := by
  rw [PermutationElement₃, pe (y := fun i => ∏ j ∈ Finset.Ioi i, (c (tv (v i)) - c (tv (w j)))) _ fun i => pe _ fun j => by rw [sub_mul, h, sub_mul]]
  split_ifs with q
  · rw [← map_zsmul, ← gl_alt.2.2, q, van]; simp only [map_prod, map_sub, act_variable]
  · obtain ⟨i, o⟩ : ∃ i, i < w.symm (v i) := by_contra fun z => q (by
      push Not at z
      have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => (w.symm (v i) : ℕ)) fun i _ => z i).1 (Equiv.sum_comp (v.trans w.symm) fun i => (i : ℕ))
      exact Equiv.ext fun i => (w.symm_apply_eq.1 (Fin.ext (this i (Finset.mem_univ i)))).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 o) (by simp)), zero_mul]
variable (tf : ∀ g ≠ 0, ∀ m, c g * m = 0 → m = 0)
include tf
theorem z1 (s : Q) (J : Finset (Fin n)) : J.Nonempty → ∀ m, (∀ k ∈ J, (∏ j ∈ J.erase k, (s - c (tv j))) * m = 0) → m = 0 := J.strongInductionOn fun J q ⟨k, x⟩ m h => by
  obtain e | ⟨l, y⟩ := (J.erase k).eq_empty_or_nonempty
  · simpa [e] using h k x
  have : ∀ k ∈ J, (J.erase k).Nonempty → (s - c (tv k)) * m = 0 := fun k x y => q _ (Finset.erase_ssubset x) y _ fun l z => by
    rw [← mul_assoc, Finset.erase_right_comm, Finset.prod_erase_mul _ (fun j => s - c (tv j)) (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase z).symm, x⟩)]; exact h l (Finset.mem_of_mem_erase z)
  have z := Finset.ne_of_mem_erase y
  exact tf _ (variable_sub_ne_zero z) m (by rw [map_sub]; linear_combination this k x ⟨l, y⟩ - this l (Finset.mem_of_mem_erase y) ⟨k, Finset.mem_erase.2 ⟨z.symm, x⟩⟩)
variable (he : ∀ k, σ (es n k) = c (es n k))
include he
theorem nst {m : Q} (h : ∀ (w : CoordinatePermutations n) e, (∀ i, σ (tv i) * e = c (tv (w i)) * e) → m * e = 0) : m = 0 := by
  have es : ∀ (τ : WeightLaurentPolynomials n →+* Q) k, τ (es n k) = (Finset.univ.val.map fun i => τ (tv i)).esymm k := fun τ k => by simp only [es, Finset.esymm_map_val, map_sum, map_prod]
  have vi : ∀ i, ∏ j, (σ (tv i) - c (tv j)) = 0 := fun i => by
    have a := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map fun i => σ (tv i))
    have b := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map fun i => c (tv i))
    simp only [← es, he, Multiset.card_map, Multiset.map_map] at a b
    have := congrArg (Polynomial.evalRingHom (σ (tv i))) (show ∏ j, (Polynomial.X - .C (c (tv j))) = ∏ j, (Polynomial.X - .C (σ (tv j))) from b.trans a.symm)
    simp only [map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
  have z : ∀ S : Finset (Fin n), ∀ m, (∀ f : Fin n → Fin n, (∏ i ∈ S, ∏ j ∈ Finset.univ.erase (f i), (σ (tv i) - c (tv j))) * m = 0) → m = 0 := fun S => S.induction_on (fun m h => by simpa using h id) fun i S x q m h =>
    z1 tf (σ (tv i)) _ ⟨i, Finset.mem_univ i⟩ m fun k _ => q _ fun f => by
      have := h (Function.update f i k)
      rw [Finset.prod_insert x, Function.update_self, Finset.prod_congr (s₁ := S) rfl fun l y => by rw [Function.update_of_ne (ne_of_mem_of_not_mem y x)]] at this
      rw [← this]; ring
  refine z Finset.univ m fun f => ?_
  set e := ∏ i, ∏ j ∈ Finset.univ.erase (f i), (σ (tv i) - c (tv j))
  have k : ∀ i, σ (tv i) * e = c (tv (f i)) * e := fun i => by
    rw [← sub_eq_zero, ← sub_mul, show e = _ from (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm, ← mul_assoc, Finset.mul_prod_erase _ (fun j => σ (tv i) - c (tv j)) (Finset.mem_univ _), vi, zero_mul]
  by_cases s : Function.Surjective f
  · exact mul_comm m e ▸ h (.ofBijective f (Finite.surjective_iff_bijective.1 s)) e k
  obtain ⟨j, s⟩ := not_forall.1 s
  rw [tf (∑ i, tv i - ∑ i, tv (f i)) (fun z => by simpa [co_sum, coeff_variable, not_exists.1 s] using congrArg (·.coeff (e1 j)) (sub_eq_zero.1 z)) e (by
    have := he 1; rw [es1] at this
    rw [map_sub, show c (∑ i, tv i) = σ (∑ i, tv i) from this.symm]; simp only [map_sum, sub_mul, Finset.sum_mul, k, sub_self]), zero_mul]
theorem mul_Pw_eq_act_mul_Pw (w g) : σ g * PermutationElement₃ σ c w = c ((gl n).act w g) * PermutationElement₃ σ c w := eig (fun i => sub_eq_zero.1 (nst tf he fun v e h => by
  rw [← sub_mul, mul_assoc, Pw_mul_eq_ite_sign_smul h]; split_ifs with q
  · rw [q]; linear_combination ((v.sign : ℤ) • c (van n)) * h i
  · exact mul_zero _)) g
theorem apply_van_eq_sum_sign_smul_Pw : c (van n) = ∑ w : CoordinatePermutations n, (w.sign : ℤ) • PermutationElement₃ σ c w := sub_eq_zero.1 (nst tf he fun v e h => by
  simp only [sub_mul, Finset.sum_mul, smul_mul_assoc, Pw_mul_eq_ite_sign_smul h, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, sub_self])
end L
end UnramifiedPlaces.BasedRingRigidity
