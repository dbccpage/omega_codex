import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial

theorem hilbertian_of_ring_equiv : HilbertianFields.HilbertianOfRingEquiv := by
  classical
  rintro K K' _ _ ⟨e⟩ H r F g hg hF
  let ψ : MvPolynomial (Fin r) K' ≃+* MvPolynomial (Fin r) K := MvPolynomial.mapEquiv (Fin r) e.symm
  let Φ : FractionRing (MvPolynomial (Fin r) K') ≃+* FractionRing (MvPolynomial (Fin r) K) := IsFractionRing.ringEquivOfRingEquiv ψ
  have c1 : ∀ f : (MvPolynomial (Fin r) K')[X], (f.map ψ.toRingHom).map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K))) =
      (f.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K')))).map Φ.toRingHom := fun f => by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun x => (IsFractionRing.ringEquivOfRingEquiv_algebraMap ψ x).symm
  obtain ⟨a, ha, hb⟩ := H r (F.image (Polynomial.map ψ.toRingHom)) (ψ g) (fun h => hg (ψ.injective (h.trans (map_zero ψ).symm))) (by
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
    rw [c1]
    exact ⟨(hF f hf).1.map (Polynomial.mapEquiv Φ), (hF f hf).2.map⟩)
  have c2 : MvPolynomial.eval (fun i => e (a i)) = e.toRingHom.comp ((MvPolynomial.eval a).comp ψ.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · show _ = e (MvPolynomial.eval a (MvPolynomial.map (e.symm : K' →+* K) (MvPolynomial.C c)))
      rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
      exact (e.apply_symm_apply c).symm
    · show _ = e (MvPolynomial.eval a (MvPolynomial.map (e.symm : K' →+* K) (MvPolynomial.X i)))
      rw [MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
  refine ⟨fun i => e (a i), ?_, fun f hf => ?_⟩
  · rw [c2]
    exact fun h => ha (e.injective (h.trans (map_zero e).symm))
  · rw [c2, ← Polynomial.map_map, ← Polynomial.map_map]
    exact (hb _ (Finset.mem_image_of_mem _ hf)).map (Polynomial.mapEquiv e)

end HilbertianFields.HilbertianProofs
