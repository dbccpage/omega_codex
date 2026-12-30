import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.HaarRestrictedProductFubini
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AdeleConjugation
namespace ArtinSoluble.X.Fr
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]
open AdeleConjugation

theorem AdeleConjugation.psi_prod (g : GlobalChoices k) {x} (h : ∀ w, cf w x = 0) : (g.ψ x : ℂ) = ∏ w, (complexPlaceAddChar₂ g w (ci w x) : ℂ) := by
  let y (w : InfinitePlace k) : RamanujanSelberg.Ad k := (Pi.single (M := fun w : InfinitePlace k => w.Completion) w ((ec w).symm (ci w x)), 0)
  have q (u w) : ci u (y w) = ec u (Pi.single (M := fun w : InfinitePlace k => w.Completion) w ((ec w).symm (ci w x)) u) := rfl
  have e : ∑ w, y w = x := ad_ext (fun u => by rw [map_sum, Fintype.sum_eq_single u fun w n => by rw [q, Pi.single_eq_of_ne' n, map_zero], q, Pi.single_eq_same, RingEquiv.apply_symm_apply])
    fun u => by rw [map_sum, h]; exact Finset.sum_const_zero
  conv_lhs => rw [← e]
  exact map_prod (Circle.coeHom.comp g.ψ.toMonoidHom) (fun w => .ofAdd (y w)) .univ

theorem archFac (H : ConjLoc) : ArchFac := by
  intro S k _ _ g N Φa x Φ h
  let e : Tr N ≃ QL.Tri N := .subtypeEquivRight (by simp)
  unfold WPhiInf
  rw [ArchimedeanIdentityIntegral, ← integral_fintype_prod_volume_eq_prod, ← integral_const_mul, integral_curry (e.prodCongr (.refl (InfinitePlace k))), integral_curry (.prodComm (InfinitePlace k) _)]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  have v : (uI N fun a b => r (e.prodCongr (.refl _) (a, b))).1 = .of fun i j => if i = j then 1 else if h : i < j then ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf fun w => r (⟨(i, j), h⟩, w) else 0 := by
    rw [uI, GlobalChoices.un, dif_pos]; rfl
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]; simp
    exact fun i j (l : j < i) => by simp [l.ne', l.not_gt]
  generalize (uI N fun a b => r (e.prodCongr (.refl _) (a, b))) = u at v ⊢
  rw [h, mul_assoc, Fix.χ, g.hψ.1, psi_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  · refine congrArg _ (Finset.prod_congr rfl fun w _ => ?_)
    have m : (Matrix.GeneralLinearGroup.map (ci w) u).1 = .of fun i j => if i = j then 1 else if h : i < j then Complex.I * r (⟨(i, j), h⟩, w) else 0 := by
      ext i j; simp [v, apply_ite (ci w), apply_dite (ci w)]
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, ← m, ← Circle.coe_inv_eq_conj, map_sum, apply_ite (ci w), map_zero, ← Matrix.coe_units_inv, GlobalChoices.act, mul_one]
    refine congrArg₂ (Φ w · * ·) ((Matrix.map_mul (f := ci w)).trans (congrArg₂ (· * ·) rfl (Matrix.ext fun i j => ?_))) rfl
    exact ci_c g H S w _
  intro w
  simp only [map_sum]
  refine Fintype.sum_eq_zero _ fun i => Fintype.sum_eq_zero _ fun j => ?_
  by_cases n : i = j <;> simp [v, n, apply_ite (cf w), apply_dite (cf w)]

end ArtinSoluble.X.Fr
