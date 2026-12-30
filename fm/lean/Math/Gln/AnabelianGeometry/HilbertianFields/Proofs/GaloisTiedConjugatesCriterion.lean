import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.SimpleRootsAndDegrees
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial IntermediateField SimpleRoots₂

theorem galoisTiedConjugatesCriterion_of_haranSpecialization (har : HilbertianFields.HaranTiedRootSpecialization) : HilbertianFields.GaloisTiedConjugatesCriterion := by
  intro K E _ _ _ _ M S n s tie H g g0 hH
  classical
  choose! a b d d0 e using fun h m => (hH h m).2.1
  obtain ⟨K', fd, le, sK, cK⟩ := exists_finiteDimensional_containing_coeffs M S H s
  obtain ⟨L, hL⟩ := tie (Module.finrank K K' * H.sup natDegree)
  have inj : Function.Injective (mapRingHom (algebraMap M E)) := map_injective _ (algebraMap M E).injective
  have cf : ∀ h ∈ H, ∀ i j, ((h.map (mapRingHom (algebraMap M E))).coeff i).coeff j ∈ K' := fun h m i j => by
    rw [coeff_map, coe_mapRingHom, coeff_map]
    exact cK h m i j
  obtain ⟨t, tK, t0, ht⟩ := har K E K' L (H.image (Polynomial.map (mapRingHom (algebraMap M E))))
    ((g * ∏ h ∈ H, d h).map (algebraMap M E)) n (Polynomial.map_ne_zero (mul_ne_zero g0 (Finset.prod_ne_zero_iff.2 d0))) (by
      intro h' m'
      obtain ⟨h, m, rfl⟩ := Finset.mem_image.1 m'
      refine ⟨(hH h m).1.map _, ⟨(a h).map (mapRingHom (algebraMap M E)), (b h).map (mapRingHom (algebraMap M E)),
        mapRingHom (algebraMap M E) (d h), (map_ne_zero_iff _ inj).2 (d0 h m), ?_⟩, cf h m⟩
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e h m, map_C])
  obtain ⟨τ, rfl⟩ : ∃ τ : M, algebraMap M E τ = t := ⟨⟨t, le tK⟩, rfl⟩
  rw [eval_map_apply, map_ne_zero_iff _ (algebraMap M E).injective, eval_mul, eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at t0
  refine ⟨τ, t0.1, fun h m x z => ?_⟩
  have z' : (h.map (mapRingHom (algebraMap M E))).evalEval (algebraMap M E τ) (algebraMap M E x) = 0 := by
    rw [map_mapRingHom_evalEval, z, map_zero]
  have mo := (hH h m).1.map (mapRingHom (algebraMap M E))
  have dg := natDegree_minpoly_le_finrank_mul_of_monic K' (x := algebraMap M E x) (mo.map (evalRingHom (algebraMap M E τ)))
    (fun i => by rw [coeff_map]; exact eval_mem_of_coeff_mem K' (cf h m i) tK) (by rw [map_evalRingHom_eval]; exact z')
  rw [mo.natDegree_map, (hH h m).1.natDegree_map] at dg
  obtain ⟨P, r, v⟩ := ht _ (Finset.mem_image_of_mem _ m) _ z' fun u p q => hL _ x.2
    (dg.trans (Nat.mul_le_mul_left _ (Finset.le_sup (f := natDegree) m))) u p fun c ⟨y, y1, y2⟩ => q c ⟨y, sK y y1, y2⟩
  obtain ⟨y, hy⟩ := exists_isRoot_of_galois_descent (e h m) (t0.2 h m) r v
  exact (hH h m).2.2 y hy
end HilbertianFields.HilbertianProofs
