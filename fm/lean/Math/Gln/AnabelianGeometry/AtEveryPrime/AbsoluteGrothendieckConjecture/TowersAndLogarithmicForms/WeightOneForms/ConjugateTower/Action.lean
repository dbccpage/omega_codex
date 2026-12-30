import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Field
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.SemidirectConjugation

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)

abbrev omSAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

theorem galoisPart_conj₂_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : omSAtEveryPrime (f * e * f⁻¹) = omSAtEveryPrime f * omSAtEveryPrime e * (omSAtEveryPrime f)⁻¹ := by
  simp [omSAtEveryPrime]

theorem galoisPart_inv_conj₂_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : omSAtEveryPrime (f⁻¹ * e * f) = (omSAtEveryPrime f)⁻¹ * omSAtEveryPrime e * omSAtEveryPrime f := by
  simp [omSAtEveryPrime]

def omEAtEveryPrime : Subgroup (ArithSemidirectProduct₂AtEveryPrime A) := T.E.map ((MulAut.conj f : ArithSemidirectProduct₂AtEveryPrime A ≃* ArithSemidirectProduct₂AtEveryPrime A) : ArithSemidirectProduct₂AtEveryPrime A →* ArithSemidirectProduct₂AtEveryPrime A)

theorem mem_conjSubgroup_iff₃_atEveryPrime (x : ArithSemidirectProduct₂AtEveryPrime A) : x ∈ omEAtEveryPrime T f ↔ f⁻¹ * x * f ∈ T.E := by
  rw [omEAtEveryPrime, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

def conjSubgroupEquivAtEveryPrime : T.E ≃* omEAtEveryPrime T f := MulEquiv.subgroupMap (MulAut.conj f) T.E

theorem conjSubgroupEquiv_apply_atEveryPrime (e : T.E) : ((conjSubgroupEquivAtEveryPrime T f e : omEAtEveryPrime T f) : ArithSemidirectProduct₂AtEveryPrime A) = f * e * f⁻¹ := by
  rfl

theorem conjSubgroupEquiv_symm_atEveryPrime (e' : omEAtEveryPrime T f) : (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProduct₂AtEveryPrime A) = f⁻¹ * e' * f := by
  have h := conjSubgroupEquiv_apply_atEveryPrime T f ((conjSubgroupEquivAtEveryPrime T f).symm e')
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; group

def conjSubgroupActionAtEveryPrime : omEAtEveryPrime T f →* RingAut (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) := T.act.comp (conjSubgroupEquivAtEveryPrime T f).symm.toMonoidHom

theorem conjSubgroupAction_apply_atEveryPrime (e' : omEAtEveryPrime T f) (z : T.KK) : conjSubgroupActionAtEveryPrime T f e' z = T.act ((conjSubgroupEquivAtEveryPrime T f).symm e') z := rfl

theorem conjSubgroupAction_iso_atEveryPrime (e : T.E) (z : T.KK) : conjSubgroupActionAtEveryPrime T f (conjSubgroupEquivAtEveryPrime T f e) z = T.act e z := by
  rw [conjSubgroupAction_apply_atEveryPrime, MulEquiv.symm_apply_apply]

theorem conjSubgroupAction_algebraMap_atEveryPrime (e' : omEAtEveryPrime T f) (s : Qb p) :
    conjSubgroupActionAtEveryPrime T f e' (algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) ((((e' : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) s) := by
  rw [twistedConstantsField_algebraMap_atEveryPrime, twistedConstantsField_algebraMap_atEveryPrime, conjSubgroupAction_apply_atEveryPrime, T.semi]
  congr 1
  have h := galoisPart_inv_conj₂_atEveryPrime f (e' : ArithSemidirectProduct₂AtEveryPrime A)
  simp only [omSAtEveryPrime] at h
  rw [← conjSubgroupEquiv_symm_atEveryPrime T f e'] at h
  rw [h, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  congr 2
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem conjSubgroupAction_fixes_ratFunc_atEveryPrime (e' : omEAtEveryPrime T f) (he : (e' : ArithSemidirectProduct₂AtEveryPrime A).right = 1) (r : RatFunc (Qb p)) :
    conjSubgroupActionAtEveryPrime T f e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) r := by
  rw [twistedConstantsField_algebraMap_ratFunc_atEveryPrime, conjSubgroupAction_apply_atEveryPrime]
  refine T.fixX _ ?_ _
  rw [conjSubgroupEquiv_symm_atEveryPrime]
  simp [he]

theorem conjSubgroupAction_injective₆_atEveryPrime : Function.Injective (conjSubgroupActionAtEveryPrime T f) :=
  T.faith.comp (conjSubgroupEquivAtEveryPrime T f).symm.injective

theorem isClosed_inl_mem_conjSubgroup₃_atEveryPrime : IsClosed {d : X.F | SemidirectProduct.inl d ∈ omEAtEveryPrime T f} := by
  have h : {d : X.F | SemidirectProduct.inl d ∈ omEAtEveryPrime T f} =
      (omKAtEveryPrime A f).symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_conjSubgroup_iff₃_atEveryPrime, inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime]
  rw [h]
  exact T.D_closed.preimage (continuous_kernelConj_symm_atEveryPrime A f)

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
