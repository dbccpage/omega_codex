import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup

namespace AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

abbrev classQuotient : Type := padicRationalSpace p S.h ⧸ smallNormSubgroup S

theorem constantCoeff_expLin (lam : Fin S.g → Cp) : constantCoeff (S.expLin lam) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show (∏ i, lam i ^ (0 : Fin S.g →₀ ℕ) i / (((0 : Fin S.g →₀ ℕ) i).factorial : Cp)) = 1
  simp

def classEvalRep : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* AddMonoidAlgebra Cp (classQuotient S) :=
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap Cp (AddMonoidAlgebra Cp (classQuotient S))).comp constantCoeff)
    ((AddMonoidAlgebra.of Cp (classQuotient S)).comp
      (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (smallNormSubgroup S))))
    (fun _ _ => Commute.all _ _)

theorem classEvalRep_single (a : padicRationalSpace p S.h) (f : S.PS) :
    classEvalRep S (AddMonoidAlgebra.single a f) =
      AddMonoidAlgebra.single (QuotientAddGroup.mk a : classQuotient S) (constantCoeff f) := by
  rw [classEvalRep, AddMonoidAlgebra.liftNCRingHom_single]
  simp only [RingHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp]
  rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rfl

theorem classEvalRep_rel : ∀ x ∈ Ideal.span S.rel, classEvalRep S x = 0 := by
  intro x hx
  have hle : Ideal.span S.rel ≤ RingHom.ker (classEvalRep S) := by
    rw [Ideal.span_le]
    rintro y ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, classEvalRep_single, classEvalRep_single,
      constantCoeff_expLin, map_one, sub_eq_zero]
    congr 1
    rw [QuotientAddGroup.mk_zero, QuotientAddGroup.eq_zero_iff]
    exact ht
  exact hle hx

def classEval : S.Ainf →+* AddMonoidAlgebra Cp (classQuotient S) :=
  Ideal.Quotient.lift (Ideal.span S.rel) (classEvalRep S) (classEvalRep_rel S)

theorem classEval_mono (a : padicRationalSpace p S.h) (f : S.PS) :
    classEval S (S.mono a f) =
      AddMonoidAlgebra.single (QuotientAddGroup.mk a : classQuotient S) (constantCoeff f) := by
  rw [classEval, W4Base.mono, Ideal.Quotient.lift_mk, classEvalRep_single]

def augmentationRep : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* Cp :=
  AddMonoidAlgebra.liftNCRingHom constantCoeff 1 (fun _ _ => Commute.all _ _)

theorem augmentationRep_single (a : padicRationalSpace p S.h) (f : S.PS) :
    augmentationRep S (AddMonoidAlgebra.single a f) = constantCoeff f := by
  rw [augmentationRep, AddMonoidAlgebra.liftNCRingHom_single, MonoidHom.one_apply, mul_one]

theorem augmentationRep_rel : ∀ x ∈ Ideal.span S.rel, augmentationRep S x = 0 := by
  intro x hx
  have hle : Ideal.span S.rel ≤ RingHom.ker (augmentationRep S) := by
    rw [Ideal.span_le]
    rintro y ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, augmentationRep_single, augmentationRep_single,
      constantCoeff_expLin, map_one, sub_self]
  exact hle hx

def augmentationHom : S.Ainf →+* Cp :=
  Ideal.Quotient.lift (Ideal.span S.rel) (augmentationRep S) (augmentationRep_rel S)

theorem augmentationHom_mono (a : padicRationalSpace p S.h) (f : S.PS) :
    augmentationHom S (S.mono a f) = constantCoeff f := by
  rw [augmentationHom, W4Base.mono, Ideal.Quotient.lift_mk, augmentationRep_single]

end

end AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation
