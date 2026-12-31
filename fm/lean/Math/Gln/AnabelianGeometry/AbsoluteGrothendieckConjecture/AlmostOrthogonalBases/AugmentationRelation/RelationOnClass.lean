import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AugmentationRelation.EvaluationMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def classCoeff (x : padicRationalSpace p S.h) : S.Ainf →+ Cp :=
  ((Finsupp.applyAddHom (QuotientAddGroup.mk x : classQuotient S)).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := Cp) (M := classQuotient S)).toAddMonoidHom).comp
    (classEval S).toAddMonoidHom

open Classical in
theorem classCoeff_mono (x a : padicRationalSpace p S.h) (f : S.PS) :
    classCoeff S x (S.mono a f) = if a - x ∈ S.T then constantCoeff f else 0 := by
  simp only [classCoeff, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, classEval_mono]
  show (AddMonoidAlgebra.single (QuotientAddGroup.mk a : classQuotient S) (constantCoeff f)).coeff
    (QuotientAddGroup.mk x) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : (QuotientAddGroup.mk a : classQuotient S) = QuotientAddGroup.mk x ↔ a - x ∈ S.T := by
    rw [QuotientAddGroup.eq]
    constructor
    · intro h
      have := neg_mem_small₂ S h
      rwa [show -(-a + x) = a - x by abel] at this
    · intro h
      have := neg_mem_small₂ S h
      rwa [show -(a - x) = -a + x by abel] at this
  by_cases h : a - x ∈ S.T
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem sum_mono_mul_mono_sub_one (t : Finset (padicRationalSpace p S.h)) (u : padicRationalSpace p S.h → S.PS)
    (γ : padicRationalSpace p S.h) :
    (∑ b ∈ t, S.mono b (u b)) * (S.mono γ 1 - 1) =
      ∑ b ∈ t, (S.mono (b + γ) (u b) - S.mono b (u b)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_sub, mul_one, mono_mul_mono_eq, mul_one]

theorem norm_constantCoeff_le_gauss {F : Subfield Cp} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra F) :
    ‖constantCoeff f‖ ≤ S.gauss f := by
  have hr : MvPowerSeries.IsRestricted S.rad f := (Subring.mem_inf.1 hf).1
  have h := MvPowerSeries.le_gaussNorm (fun a : Cp => ‖a‖) S.rad f
    (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.hasGaussNorm_of_isRestricted₂ hr) 0
  rw [Finsupp.prod_zero_index, mul_one, coeff_zero_eq_constantCoeff_apply] at h
  exact h

end

end AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation
