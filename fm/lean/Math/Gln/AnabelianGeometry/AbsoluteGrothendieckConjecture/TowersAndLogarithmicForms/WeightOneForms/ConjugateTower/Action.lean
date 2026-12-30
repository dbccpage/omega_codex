import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.SemidirectConjugation

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (f : ArithSemidirectProduct₂ A)

abbrev omS (e : ArithSemidirectProduct₂ A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

theorem galoisPart_conj₂ (e : ArithSemidirectProduct₂ A) : omS (f * e * f⁻¹) = omS f * omS e * (omS f)⁻¹ := by
  simp [omS]

theorem galoisPart_inv_conj₂ (e : ArithSemidirectProduct₂ A) : omS (f⁻¹ * e * f) = (omS f)⁻¹ * omS e * omS f := by
  simp [omS]

def omE : Subgroup (ArithSemidirectProduct₂ A) := T.E.map ((MulAut.conj f : ArithSemidirectProduct₂ A ≃* ArithSemidirectProduct₂ A) : ArithSemidirectProduct₂ A →* ArithSemidirectProduct₂ A)

theorem mem_conjSubgroup_iff₃ (x : ArithSemidirectProduct₂ A) : x ∈ omE T f ↔ f⁻¹ * x * f ∈ T.E := by
  rw [omE, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

def conjSubgroupEquiv : T.E ≃* omE T f := MulEquiv.subgroupMap (MulAut.conj f) T.E

theorem conjSubgroupEquiv_apply (e : T.E) : ((conjSubgroupEquiv T f e : omE T f) : ArithSemidirectProduct₂ A) = f * e * f⁻¹ := by
  rfl

theorem conjSubgroupEquiv_symm (e' : omE T f) : (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct₂ A) = f⁻¹ * e' * f := by
  have h := conjSubgroupEquiv_apply T f ((conjSubgroupEquiv T f).symm e')
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; group

def conjSubgroupAction : omE T f →* RingAut (TwistedConstantsField T (omS f)⁻¹) := T.act.comp (conjSubgroupEquiv T f).symm.toMonoidHom

theorem conjSubgroupAction_apply (e' : omE T f) (z : T.KK) : conjSubgroupAction T f e' z = T.act ((conjSubgroupEquiv T f).symm e') z := rfl

theorem conjSubgroupAction_iso (e : T.E) (z : T.KK) : conjSubgroupAction T f (conjSubgroupEquiv T f e) z = T.act e z := by
  rw [conjSubgroupAction_apply, MulEquiv.symm_apply_apply]

theorem conjSubgroupAction_algebraMap (e' : omE T f) (s : Qb p) :
    conjSubgroupAction T f e' (algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) ((((e' : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) s) := by
  rw [twistedConstantsField_algebraMap, twistedConstantsField_algebraMap, conjSubgroupAction_apply, T.semi]
  congr 1
  have h := galoisPart_inv_conj₂ f (e' : ArithSemidirectProduct₂ A)
  simp only [omS] at h
  rw [← conjSubgroupEquiv_symm T f e'] at h
  rw [h, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  congr 2
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem conjSubgroupAction_fixes_ratFunc (e' : omE T f) (he : (e' : ArithSemidirectProduct₂ A).right = 1) (r : RatFunc (Qb p)) :
    conjSubgroupAction T f e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r := by
  rw [twistedConstantsField_algebraMap_ratFunc, conjSubgroupAction_apply]
  refine T.fixX _ ?_ _
  rw [conjSubgroupEquiv_symm]
  simp [he]

theorem conjSubgroupAction_injective₆ : Function.Injective (conjSubgroupAction T f) :=
  T.faith.comp (conjSubgroupEquiv T f).symm.injective

theorem isClosed_inl_mem_conjSubgroup₃ : IsClosed {d : X.F | SemidirectProduct.inl d ∈ omE T f} := by
  have h : {d : X.F | SemidirectProduct.inl d ∈ omE T f} =
      (omK A f).symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_conjSubgroup_iff₃, inv_conj_inl_eq_inl_kernelConj_symm]
  rw [h]
  exact T.D_closed.preimage (continuous_kernelConj_symm A f)

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
