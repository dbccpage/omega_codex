import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.GaussPointSenTheory.Stmt UniformSpace

noncomputable section

section Con

variable (H : Type) [NontriviallyNormedField H] [IsUltrametricDist H] [CompleteSpace H]
  [CharZero H]

def ultrametricAlgClosure : Type := AlgebraicClosure H

instance ultrametricAlgClosure_field : Field (ultrametricAlgClosure H) := inferInstanceAs (Field (AlgebraicClosure H))

instance ultrametricAlgClosure_alg : Algebra H (ultrametricAlgClosure H) := inferInstanceAs (Algebra H (AlgebraicClosure H))

instance ultrametricAlgClosure_ac : IsAlgClosed (ultrametricAlgClosure H) := inferInstanceAs (IsAlgClosed (AlgebraicClosure H))

instance ultrametricAlgClosure_isAlgebraic : Algebra.IsAlgebraic H (ultrametricAlgClosure H) :=
  inferInstanceAs (Algebra.IsAlgebraic H (AlgebraicClosure H))

instance ultrametricAlgClosure_gal : IsGalois H (ultrametricAlgClosure H) :=
  inferInstanceAs (IsGalois H (AlgebraicClosure H))

instance ultrametricAlgClosure_nf : NormedField (ultrametricAlgClosure H) := spectralNorm.normedField H _

instance normedAlgebraUltrametricAlgClosure : NormedAlgebra H (ultrametricAlgClosure H) := spectralNorm.normedAlgebra H _

theorem ultrametricAlgClosure_norm (x : ultrametricAlgClosure H) : ‖x‖ = spectralNorm H (ultrametricAlgClosure H) x := rfl

instance isUltrametricDistUltrametricAlgClosure : IsUltrametricDist (ultrametricAlgClosure H) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := H) (L := ultrametricAlgClosure H))

theorem ultrametricAlgClosure_norm_alg (x : H) : ‖algebraMap H (ultrametricAlgClosure H) x‖ = ‖x‖ := spectralNorm_extends x

instance ultrametricAlgClosure_ucs : UniformContinuousConstSMul H (ultrametricAlgClosure H) :=
  uniformContinuousConstSMul_of_continuousConstSMul H (ultrametricAlgClosure H)

abbrev ultrametricAbsGaloisGroup := ultrametricAlgClosure H ≃ₐ[H] ultrametricAlgClosure H

theorem ultrametricAbsGaloisGroup_norm (σ : ultrametricAbsGaloisGroup H) (x : ultrametricAlgClosure H) : ‖σ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv σ x).symm

theorem ultrametricAbsGaloisGroup_isom (σ : ultrametricAbsGaloisGroup H) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm σ (ultrametricAbsGaloisGroup_norm H σ)

abbrev ultrametricAlgClosureCompletion := Completion (ultrametricAlgClosure H)

instance completedAlgClosure_nontriviallyNormedField : NontriviallyNormedField (ultrametricAlgClosureCompletion H) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := H)
    exact ⟨((algebraMap H (ultrametricAlgClosure H) x : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H), by
      rw [Completion.norm_coe, ultrametricAlgClosure_norm_alg]; exact hx⟩

instance isUltrametricDistCompletedAlgClosure : IsUltrametricDist (ultrametricAlgClosureCompletion H) := IsUltrametricDist.of_normedAlgebra H

instance charZeroCompletedAlgClosure : CharZero (ultrametricAlgClosureCompletion H) :=
  (RingHom.charZero_iff (algebraMap H (ultrametricAlgClosureCompletion H)).injective).mp inferInstance

instance ultrametricAlgClosureCompletion_ac : IsAlgClosed (ultrametricAlgClosureCompletion H) :=
  IsAlgClosed.of_denseRange Completion.denseRange_coe

def completedGaloisAction (σ : ultrametricAbsGaloisGroup H) : ultrametricAlgClosureCompletion H →+* ultrametricAlgClosureCompletion H :=
  Completion.mapRingHom (σ : ultrametricAlgClosure H →+* ultrametricAlgClosure H) (ultrametricAbsGaloisGroup_isom H σ).continuous

theorem completedGaloisAction_coe (σ : ultrametricAbsGaloisGroup H) (x : ultrametricAlgClosure H) :
    completedGaloisAction H σ (x : ultrametricAlgClosureCompletion H) = ((σ x : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H) :=
  Completion.mapRingHom_coe _ x

theorem completedGaloisAction_cont (σ : ultrametricAbsGaloisGroup H) : Continuous (completedGaloisAction H σ) := Completion.continuous_map

instance ultrametricAlgClosureCompletion_act : MulSemiringAction (ultrametricAbsGaloisGroup H) (ultrametricAlgClosureCompletion H) where
  smul σ x := completedGaloisAction H σ x
  one_smul x := by
    refine Completion.induction_on x (isClosed_eq (completedGaloisAction_cont H 1) continuous_id) fun a => ?_
    change completedGaloisAction H 1 (a : ultrametricAlgClosureCompletion H) = a
    rw [completedGaloisAction_coe]; rfl
  mul_smul σ τ x := by
    refine Completion.induction_on x (isClosed_eq (completedGaloisAction_cont H (σ * τ))
      ((completedGaloisAction_cont H σ).comp (completedGaloisAction_cont H τ))) fun a => ?_
    change completedGaloisAction H (σ * τ) (a : ultrametricAlgClosureCompletion H) = completedGaloisAction H σ (completedGaloisAction H τ a)
    rw [completedGaloisAction_coe, completedGaloisAction_coe, completedGaloisAction_coe]; rfl
  smul_zero σ := map_zero (completedGaloisAction H σ)
  smul_add σ := map_add (completedGaloisAction H σ)
  smul_one σ := map_one (completedGaloisAction H σ)
  smul_mul σ := map_mul (completedGaloisAction H σ)

theorem completedAlgClosure_smul_def (σ : ultrametricAbsGaloisGroup H) (x : ultrametricAlgClosureCompletion H) : σ • x = completedGaloisAction H σ x := rfl

theorem completedAlgClosure_smul_coe (σ : ultrametricAbsGaloisGroup H) (x : ultrametricAlgClosure H) :
    σ • (x : ultrametricAlgClosureCompletion H) = ((σ x : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H) := completedGaloisAction_coe H σ x

theorem completedAlgClosure_continuous_smul (σ : ultrametricAbsGaloisGroup H) : Continuous fun x : ultrametricAlgClosureCompletion H => σ • x := completedGaloisAction_cont H σ

theorem completedAlgClosure_norm_smul (σ : ultrametricAbsGaloisGroup H) (x : ultrametricAlgClosureCompletion H) : ‖σ • x‖ = ‖x‖ := by
  refine Completion.induction_on x
    (isClosed_eq (continuous_norm.comp (completedAlgClosure_continuous_smul H σ)) continuous_norm) fun a => ?_
  rw [completedAlgClosure_smul_coe, Completion.norm_coe, Completion.norm_coe, ultrametricAbsGaloisGroup_norm]

def completedAlgClosureFrame (p : ℕ) [Fact p.Prime] : completeAlgClosedFieldWithAction p where
  Cp := ultrametricAlgClosureCompletion H
  instNF := inferInstance
  instUltrametric := inferInstance
  instCS := inferInstance
  instAlgClosed₂ := inferInstance
  charZeroInstance := inferInstance
  G := ultrametricAbsGaloisGroup H
  instGr := inferInstance
  instTopologicalSpace₂ := inferInstance
  instIsTopologicalGroup₂ := inferInstance
  instMulSemiringAction₂ := inferInstance

def toCompletedAlgClosure : H →+* ultrametricAlgClosureCompletion H :=
  (Completion.coeRingHom : ultrametricAlgClosure H →+* ultrametricAlgClosureCompletion H).comp (algebraMap H (ultrametricAlgClosure H))

theorem toCompletedAlgClosure_norm (x : H) : ‖toCompletedAlgClosure H x‖ = ‖x‖ := by
  change ‖((algebraMap H (ultrametricAlgClosure H) x : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H)‖ = ‖x‖
  rw [Completion.norm_coe, ultrametricAlgClosure_norm_alg]

theorem smul_toCompletedAlgClosure (σ : ultrametricAbsGaloisGroup H) (x : H) : σ • toCompletedAlgClosure H x = toCompletedAlgClosure H x := by
  change σ • ((algebraMap H (ultrametricAlgClosure H) x : ultrametricAlgClosure H) : ultrametricAlgClosureCompletion H) = _
  rw [completedAlgClosure_smul_coe, AlgEquiv.commutes]; rfl

end Con

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
