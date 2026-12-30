import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TensorMapGaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenusTransport

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open B

attribute [local instance] constantExtensionAlgebra

section
variable (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]

@[reducible] def ClosureConstantsAlgebra : Algebra k (closureConstantSubfield k K) :=
  (BaseToConstants (ka := k) (K := K)).toAlgebra

theorem isAlgebraic_constant_base_change :
    letI := ClosureConstantsAlgebra k K
    Algebra.IsAlgebraic k (closureConstantSubfield k K) := by
  letI := ClosureConstantsAlgebra k K
  refine ⟨fun c => ?_⟩
  obtain ⟨n, hn, hc⟩ := exists_constant_pow_card_pow_eq_self k K c
  have hc' : c ^ (Nat.card k ^ n) = c := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hc)
  refine ⟨Polynomial.X ^ (Nat.card k ^ n) - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) Finite.one_lt_card, ?_⟩
  simp [hc']

def ConstantsEquivAlgebraicClosure : closureConstantSubfield k K ≃+* AlgebraicClosure k :=
  letI := ClosureConstantsAlgebra k K
  haveI := isAlgClosed_closureConstantSubfield k K
  haveI := isAlgebraic_constant_base_change k K
  haveI : IsAlgClosure k (closureConstantSubfield k K) := ⟨inferInstance, inferInstance⟩
  (IsAlgClosure.equiv k (closureConstantSubfield k K) (AlgebraicClosure k)).toRingEquiv

theorem constantsEquivAlgebraicClosure_c (a : k) :
    ConstantsEquivAlgebraicClosure k K (BaseToConstants a) = algebraMap k (AlgebraicClosure k) a := by
  letI := ClosureConstantsAlgebra k K
  haveI := isAlgClosed_closureConstantSubfield k K
  haveI := isAlgebraic_constant_base_change k K
  haveI : IsAlgClosure k (closureConstantSubfield k K) := ⟨inferInstance, inferInstance⟩
  exact (IsAlgClosure.equiv k (closureConstantSubfield k K) (AlgebraicClosure k)).commutes a

theorem constantsEquiv_symm_algebraMap_comm (a : k) :
    algebraMap (closureConstantSubfield k K) (ConstantFieldCompositum₃ k K) ((ConstantsEquivAlgebraicClosure k K).symm (algebraMap k (AlgebraicClosure k) a)) =
      algebraMap K (ConstantFieldCompositum₃ k K) (algebraMap k K a) := by
  rw [← constantsEquivAlgebraicClosure_c k K a, RingEquiv.symm_apply_apply, baseToConstants_coe]

end


section
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]

open scoped TensorProduct

def TensorToConstantExtension (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] :
    AlgebraicClosure k ⊗[k] K →+* ConstantFieldCompositum₃ k K :=
  letI : Algebra k (ConstantFieldCompositum₃ k K) := ((algebraMap K (ConstantFieldCompositum₃ k K)).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k k (ConstantFieldCompositum₃ k K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (Algebra.TensorProduct.lift
    ({ (algebraMap (closureConstantSubfield k K) (ConstantFieldCompositum₃ k K)).comp (ConstantsEquivAlgebraicClosure k K).symm.toRingHom with
        commutes' := fun a => constantsEquiv_symm_algebraMap_comm k K a } : AlgebraicClosure k →ₐ[k] ConstantFieldCompositum₃ k K)
    ({ algebraMap K (ConstantFieldCompositum₃ k K) with commutes' := fun _ => rfl } : K →ₐ[k] ConstantFieldCompositum₃ k K)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorToConstantExtension_tmul (a : AlgebraicClosure k) (x : K) :
    TensorToConstantExtension k K (a ⊗ₜ x) =
      algebraMap (closureConstantSubfield k K) (ConstantFieldCompositum₃ k K) ((ConstantsEquivAlgebraicClosure k K).symm a) * algebraMap K (ConstantFieldCompositum₃ k K) x := by
  simp [TensorToConstantExtension, Algebra.TensorProduct.lift_tmul]

variable {F : Type} [Field F] [Algebra (AlgebraicClosure k) F] {ι : K →+* F}
  {s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F} {Q : ℕ}

def BaseChangeToConstantExtension (hK : IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) : F →+* ConstantFieldCompositum₃ k K :=
  (TensorToConstantExtension k K).comp
    (RingEquiv.ofBijective _ (constantTensorMap_bij k K Q F ι s hK h)).symm.toRingHom

theorem baseChangeToConstantExtension_const (hK : IsFunField k K) (h : IsConstantBaseChange k K Q F ι s)
    (a : AlgebraicClosure k) :
    BaseChangeToConstantExtension hK h (algebraMap (AlgebraicClosure k) F a) =
      algebraMap (closureConstantSubfield k K) (ConstantFieldCompositum₃ k K) ((ConstantsEquivAlgebraicClosure k K).symm a) := by
  have e : (RingEquiv.ofBijective _ (constantTensorMap_bij k K Q F ι s hK h)).symm
      (algebraMap (AlgebraicClosure k) F a) = a ⊗ₜ 1 := by
    rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, constantTensorMap_tmul, map_one,
      mul_one]
  simp only [BaseChangeToConstantExtension, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, e, tensorToConstantExtension_tmul, map_one, mul_one]

theorem baseChangeToConstantExtension_iota (hK : IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (x : K) :
    BaseChangeToConstantExtension hK h (ι x) = algebraMap K (ConstantFieldCompositum₃ k K) x := by
  have e : (RingEquiv.ofBijective _ (constantTensorMap_bij k K Q F ι s hK h)).symm
      (ι x) = 1 ⊗ₜ x := by
    rw [RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, constantTensorMap_tmul, map_one,
      one_mul]
  simp only [BaseChangeToConstantExtension, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, e, tensorToConstantExtension_tmul, map_one, one_mul]

end

section
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
variable {F : Type} [Field F] [Algebra (AlgebraicClosure k) F] {ι : K →+* F}
  {s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F} {Q : ℕ}

theorem baseChangeToConstantExtension_surj (hK : IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) :
    Function.Surjective (BaseChangeToConstantExtension hK h) := by
  intro y
  let S : Subfield (ConstantFieldCompositum₃ k K) := (BaseChangeToConstantExtension hK h).fieldRange
  let T : IntermediateField K (AlgebraicClosure K) :=
    { S.map (ConstantFieldCompositum₃ k K).val.toRingHom with
      algebraMap_mem' := fun x =>
        ⟨algebraMap K (ConstantFieldCompositum₃ k K) x, ⟨ι x, baseChangeToConstantExtension_iota hK h x⟩, rfl⟩ }
  have hle : ConstantFieldCompositum₃ k K ≤ T := by
    show IntermediateField.adjoin K (constSet k (AlgebraicClosure K)) ≤ T
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hxc : x ∈ closureConstantSubfield k K := Subfield.subset_closure hx
    refine ⟨algebraMap (closureConstantSubfield k K) (ConstantFieldCompositum₃ k K) ⟨x, hxc⟩,
      ⟨algebraMap (AlgebraicClosure k) F (ConstantsEquivAlgebraicClosure k K ⟨x, hxc⟩), ?_⟩, rfl⟩
    rw [baseChangeToConstantExtension_const, RingEquiv.symm_apply_apply]
  obtain ⟨z, hzS, hz⟩ := hle y.2
  obtain ⟨f, hf⟩ := hzS
  exact ⟨f, hf.trans (Subtype.ext hz)⟩

def ConstantExtensionEquivBaseChange (hK : IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) : ConstantFieldCompositum₃ k K ≃+* F :=
  (RingEquiv.ofBijective _ ⟨(BaseChangeToConstantExtension hK h).injective, baseChangeToConstantExtension_surj hK h⟩).symm

theorem constantExtensionEquivBaseChange_const (hK : IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (c : closureConstantSubfield k K) :
    ConstantExtensionEquivBaseChange hK h (algebraMap (closureConstantSubfield k K) (ConstantFieldCompositum₃ k K) c) =
      algebraMap (AlgebraicClosure k) F (ConstantsEquivAlgebraicClosure k K c) := by
  rw [ConstantExtensionEquivBaseChange, RingEquiv.symm_apply_eq]
  show _ = BaseChangeToConstantExtension hK h _
  rw [baseChangeToConstantExtension_const, RingEquiv.symm_apply_apply]

theorem isGenus_of_isConstantBaseChange (hK : IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) {g : ℤ}
    (hg : IsGenus k K g) : IsGenus (AlgebraicClosure k) F g :=
  isGenus_of_ringEquiv (ConstantsEquivAlgebraicClosure k K) (ConstantExtensionEquivBaseChange hK h) (constantExtensionEquivBaseChange_const hK h)
    (isGenus_constantExtension_closure hK hg)

end

end ConstantBaseChange
end G
end PadicSections

end
