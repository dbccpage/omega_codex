import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Places

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)

theorem eq_inl_kernelConj_conjSubgroupEquiv_symm_atEveryPrime (e : omEAtEveryPrime T.toPre0AtEveryPrime f) (he : (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1) :
    (e : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (omKAtEveryPrime A f (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : ArithSemidirectProduct₂AtEveryPrime A).left) := by
  have k1 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := by rw [conjSubgroupEquiv_symm_atEveryPrime]; simp [he]
  have k2 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : ArithSemidirectProduct₂AtEveryPrime A) =
      SemidirectProduct.inl (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : ArithSemidirectProduct₂AtEveryPrime A).left :=
    SemidirectProduct.ext rfl (by rw [k1]; rfl)
  rw [← conj_inl_eq_inl_kernelConj_atEveryPrime, ← k2, conjSubgroupEquiv_symm_atEveryPrime]
  group

theorem conjSubgroupAction_stabilizer_mem_cusp_atEveryPrime (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) : ∃ (c : Fin X.n) (t : X.F),
    ∀ e : omEAtEveryPrime T.toPre0AtEveryPrime f, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f e z ∈ O.1) →
      (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, ht⟩ := T.cusp (placeOfConjugateAtEveryPrime T f O)
  obtain ⟨e0, he0, he1, he2⟩ := A.marked c
  obtain ⟨t1, ht1⟩ := he2 f.right
  refine ⟨c, omKAtEveryPrime A f t * f.left * t1, fun e he hst => ?_⟩
  have k1 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := by rw [conjSubgroupEquiv_symm_atEveryPrime]; simp [he]
  have k2 := ht _ k1 hst
  rw [eq_inl_kernelConj_conjSubgroupEquiv_symm_atEveryPrime T f e he, SemidirectProduct.left_inl]
  have k4 := continuous_hom_map_mem_procyclic_atEveryPrime (omKAtEveryPrime A f).toMonoidHom (continuous_kernelConj₂_atEveryPrime A f) _ _ k2
  have k5 : (omKAtEveryPrime A f).toMonoidHom (t * X.x c * t⁻¹) = (omKAtEveryPrime A f t * f.left * t1) *
      e0 (Multiplicative.ofAdd ((padicCyclotomicChar ((f.right : A.G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) *
      (omKAtEveryPrime A f t * f.left * t1)⁻¹ := by
    simp only [MulEquiv.coe_toMonoidHom, kernelConj_apply_atEveryPrime, map_mul, map_inv, ht1]
    group
  rw [k5] at k4
  have k6 := continuous_hom_map_mem_procyclic_atEveryPrime (MulAut.conj (omKAtEveryPrime A f t * f.left * t1)).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) _ _ (padicHom_mem_procyclic_apply_one_atEveryPrime e0 he0
      ((padicCyclotomicChar ((f.right : A.G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, he1] at k6
  exact mem_procyclic_trans₃_atEveryPrime _ _ _ k6 k4

def conjugatePretower₃AtEveryPrime : PreAtEveryPrime A where
  toPre0AtEveryPrime := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f
  ram := conjSubgroupAction_ramified_places_finite₂_atEveryPrime T f
  cusp := conjSubgroupAction_stabilizer_mem_cusp_atEveryPrime T f

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
