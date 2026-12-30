import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.EqualNormRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.Roots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.Degree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.Density

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

theorem minpolyCoeffBounds_of_weightedDegreeRules (hW : WeightedDegreeRules) : MinpolyCoeffBounds := by
  intro p _ CC _ _ _ _ _ S x F hP
  have hP' := hP
  obtain ⟨hFm, hFx, hFmin⟩ := hP
  have hinj : Function.Injective (ev S) := AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.evalAtCoordinates_inj S
  obtain ⟨-, -, -, -, hex, hmin⟩ := hW S.C' CC S.g (ev S) hinj
  obtain ⟨c0, hc0⟩ := hex x F hFm hFx
  refine ⟨F.natDegree * c0, fun d Z hZd hZn => ?_⟩
  have hzW := hasDegreeAtMost_eval_of_degLe_coeff hW (ev S) hinj x c0 F.natDegree d hc0 Z hZd hZn
  set z := Z.eval₂ (ev S) x
  letI : Algebra (MvPolynomial (Fin S.g) S.C') CC := (ev S).toAlgebra
  haveI : Module.IsTorsionFree (MvPolynomial (Fin S.g) S.C') CC :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hae : ∀ (P : Polynomial (MvPolynomial (Fin S.g) S.C')) (w : CC),
      aeval w P = P.eval₂ (ev S) w := fun P w => rfl
  have hzi : IsIntegral (MvPolynomial (Fin S.g) S.C') z := by
    obtain ⟨χ0, ⟨hm0, -⟩, h0⟩ := hzW
    exact ⟨χ0, hm0, h0⟩
  set χ := minpoly (MvPolynomial (Fin S.g) S.C') z
  have hχm : χ.Monic := minpoly.monic hzi
  have hχz : χ.eval₂ (ev S) z = 0 := minpoly.aeval _ z
  have hleast : ∀ q : Polynomial (MvPolynomial (Fin S.g) S.C'), q ≠ 0 → q.eval₂ (ev S) z = 0 →
      χ.natDegree ≤ q.natDegree := fun q hq0 hq =>
    natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hzi hq) hq0
  have hWP := hmin _ z χ hzW hχm hχz hleast
  have hdeg : (χ.map (ev S)).natDegree = χ.natDegree := natDegree_map_eq_of_injective hinj χ
  have hroot : ∀ w ∈ (χ.map (ev S)).roots, ‖w‖ = ‖z‖ := by
    intro w hw
    have hw0 : aeval w χ = 0 := by
      have := (mem_roots'.1 hw).2
      rw [IsRoot.def, eval_map] at this
      exact this
    obtain ⟨x', hx'F, hx'w⟩ := exists_root_eq_aeval_of_minpoly_root hinj F Z x hFm hFx hzi w hw0
    obtain ⟨σ, hσn, hσK, hσx⟩ := exists_isometric_conj_root_fixing_FF0 S x F hP' x' hx'F
    have hσev : σ.toRingHom.comp (ev S) = ev S := by
      exact RingHom.ext fun P => hσK _ (ev_mem_FF0 S P)
    have : w = σ z := by
      rw [hx'w, hae, ← hσx]
      change _ = σ.toRingHom (Z.eval₂ (ev S) x)
      rw [Polynomial.hom_eval₂, hσev]; rfl
    rw [this, hσn]
  obtain ⟨hco, hc00⟩ := norm_coeff_le_of_roots_norm_eq (χ.map (ev S)) (hχm.map _) (IsAlgClosed.splits _)
    (norm_nonneg z) hroot
  refine ⟨χ, hWP, minpoly.natDegree_pos hzi, ?_, fun j => ?_, ?_⟩
  ·
    have hF1 : F ≠ 1 := by
      rintro rfl; rw [eval₂_one] at hFx; exact one_ne_zero hFx
    have hcomp : (χ.comp Z).eval₂ (ev S) x = 0 := by rw [eval₂_comp]; exact hχz
    set R := χ.comp Z %ₘ F
    have hR : R.eval₂ (ev S) x = 0 := by
      have h := modByMonic_add_div (χ.comp Z) F
      rw [← h, eval₂_add, eval₂_mul, hFx, zero_mul, add_zero] at hcomp
      exact hcomp
    refine (modByMonic_eq_zero_iff_dvd hFm).1 ?_
    by_contra hR0
    have h1 := hFmin (R.map (ev S)) ((Polynomial.map_ne_zero_iff hinj).2 hR0)
      (fun n => by rw [coeff_map]; exact ev_mem_FF0 S _) (by rw [eval_map]; exact hR)
    rw [natDegree_map_eq_of_injective hinj] at h1
    exact absurd (natDegree_modByMonic_lt _ hFm hF1) (not_lt.2 h1)
  · have := hco j; rw [coeff_map, hdeg] at this; exact this
  · rw [coeff_map, hdeg] at hc00; exact hc00

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
