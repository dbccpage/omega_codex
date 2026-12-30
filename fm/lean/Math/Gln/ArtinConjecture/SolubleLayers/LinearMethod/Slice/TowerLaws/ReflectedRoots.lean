import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
namespace ArtinSoluble.L.SliceTheory.Inst
open Polynomial Z
variable {k Λ : Type} [Field k] [CommRing Λ] [IsDomain Λ]

theorem reflect_ofRoots (a : Multiset k) : (ofRoots a).reverse = .C (ofRoots a).leadingCoeff * ofRoots (a.map (·⁻¹)) ∧
    ∀ f ≠ 0, (ofRoots (a.map (· ^ f))).natDegree = (ofRoots a).natDegree := by
  induction a using Multiset.induction with
  | empty => simp [ofRoots, reverse]
  | cons x a ih =>
    simp only [Multiset.map_cons, ofRoots_cons]
    obtain rfl | n := eq_or_ne x 0
    · simpa +contextual using ih
    have d {x : k} (n : x ≠ 0) : (1 - .C x * X : k[X]).natDegree = 1 := by compute_degree!
    have z {x : k} (n : x ≠ 0) := ne_zero_of_natDegree_gt (d n).ge
    refine ⟨?_, fun f h => ?_⟩
    · rw [reverse_mul_of_domain, ih.1, leadingCoeff_mul, C_mul, mul_mul_mul_comm, reverse]
      congr 1
      rw [leadingCoeff, d n]
      simp [coeff_one, mul_sub, ← mul_assoc, ← C_mul, n]; ring
    · rw [natDegree_mul (z n) (ofRoots_ne_zero _), natDegree_mul (z (pow_ne_zero f n)) (ofRoots_ne_zero _), ih.2 f h, d n, d (pow_ne_zero f n)]

theorem reflect_pow {P Q P' Q' : Λ[X]} {f n : ℕ} (hf : f ≠ 0) (hP : RootsPow f P P') (hQ : RootsPow f Q Q') (h0 : P.coeff 0 = 1) (deg : P.natDegree ≤ n)
    (e : P.reflect n = .C (P.coeff n) * Q) : P'.natDegree ≤ n ∧ P'.reflect n = .C (P'.coeff n) * Q' := by
  obtain ⟨k, _, _, j, inj⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (j : Λ →+* k), Function.Injective j :=
    ⟨AlgebraicClosure (FractionRing Λ), _, inferInstance, (algebraMap (FractionRing Λ) _).comp (algebraMap _ _),
      (algebraMap (FractionRing Λ) (AlgebraicClosure (FractionRing Λ))).injective.comp (IsFractionRing.injective Λ (FractionRing Λ))⟩
  have ne : P.coeff n ≠ 0 := left_ne_zero_of_mul_eq_one (b := Q.coeff n) (by rw [← coeff_C_mul, ← e]; simpa using h0)
  obtain ⟨a, ha⟩ := exists_ofRoots (P := P.map j) (by simp [h0])
  have d : (ofRoots a).natDegree = n := by rw [← ha, natDegree_map_eq_of_injective inj, natDegree_eq_of_le_of_coeff_ne_zero deg ne]
  have key {P Q : Λ[X]} {a} (ha : P.map j = ofRoots a) (d : (ofRoots a).natDegree = n) : P.reflect n = .C (P.coeff n) * Q ↔ Q.map j = ofRoots (a.map (·⁻¹)) := by
    rw [← (map_injective j inj).eq_iff, ← reflect_map, Polynomial.map_mul, map_C, ← coeff_map, ha, ← d, ← reverse, (reflect_ofRoots a).1, eq_comm]
    exact mul_right_inj' (C_ne_zero.2 (leadingCoeff_ne_zero.2 (ofRoots_ne_zero a)))
  have d' := ((reflect_ofRoots a).2 f hf).trans d
  refine ⟨by rw [← natDegree_map_eq_of_injective inj, hP k j a ha, d'], (key (hP k j a ha) d').2 ?_⟩
  rw [hQ k j _ ((key ha d).1 e)]; simp

end ArtinSoluble.L.SliceTheory.Inst
