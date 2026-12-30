import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Places

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre A) (f : ArithSemidirectProduct₂ A)

theorem eq_inl_kernelConj_conjSubgroupEquiv_symm (e : omE T.toPre0 f) (he : (e : ArithSemidirectProduct₂ A).right = 1) :
    (e : ArithSemidirectProduct₂ A) = SemidirectProduct.inl (omK A f (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct₂ A).left) := by
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct₂ A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he]
  have k2 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct₂ A) =
      SemidirectProduct.inl (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct₂ A).left :=
    SemidirectProduct.ext rfl (by rw [k1]; rfl)
  rw [← conj_inl_eq_inl_kernelConj, ← k2, conjSubgroupEquiv_symm]
  group

theorem conjSubgroupAction_stabilizer_mem_cusp (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : ∃ (c : Fin X.n) (t : X.F),
    ∀ e : omE T.toPre0 f, (e : ArithSemidirectProduct₂ A).right = 1 → (∀ z, z ∈ O.1 ↔ conjSubgroupAction T.toPre0 f e z ∈ O.1) →
      (e : ArithSemidirectProduct₂ A).left ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, ht⟩ := T.cusp (placeOfConjugate T f O)
  obtain ⟨e0, he0, he1, he2⟩ := A.marked c
  obtain ⟨t1, ht1⟩ := he2 f.right
  refine ⟨c, omK A f t * f.left * t1, fun e he hst => ?_⟩
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct₂ A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he]
  have k2 := ht _ k1 hst
  rw [eq_inl_kernelConj_conjSubgroupEquiv_symm T f e he, SemidirectProduct.left_inl]
  have k4 := continuous_hom_map_mem_procyclic (omK A f).toMonoidHom (continuous_kernelConj₂ A f) _ _ k2
  have k5 : (omK A f).toMonoidHom (t * X.x c * t⁻¹) = (omK A f t * f.left * t1) *
      e0 (Multiplicative.ofAdd ((padicCyclotomicChar ((f.right : A.G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) *
      (omK A f t * f.left * t1)⁻¹ := by
    simp only [MulEquiv.coe_toMonoidHom, kernelConj_apply, map_mul, map_inv, ht1]
    group
  rw [k5] at k4
  have k6 := continuous_hom_map_mem_procyclic (MulAut.conj (omK A f t * f.left * t1)).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) _ _ (padicHom_mem_procyclic_apply_one e0 he0
      ((padicCyclotomicChar ((f.right : A.G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, he1] at k6
  exact mem_procyclic_trans₃ _ _ _ k6 k4

def conjugatePretower₃ : Pre A where
  toPre0 := conjBarePretower T.toPre0 f
  ram := conjSubgroupAction_ramified_places_finite₂ T f
  cusp := conjSubgroupAction_stabilizer_mem_cusp T f

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
