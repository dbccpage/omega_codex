import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.PiecesMeasurePreserving
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section
variable {n r j : ℕ}

def mulColumnUnipotentInv (c : Fin (j - 1 + r - n + 1) → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K) : Fin (j - r) × Fin r → Q.x.K :=
  fun p => ∑ s : Fin r, X (p.1, s) * cMat Q r (-c) s p.2

def shF (c : Fin (j - 1 + r - n + 1) → Q.x.K) (X : Fin (j - r) × Fin r → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    QL.TYd n r j → Q.x.K := fun p =>
  if h : p.1.1.val < j - r then (∑ s : Fin r, X (⟨p.1.1.val, h⟩, s) * cHat Q r c s) * wB Q yk p.1.2 else 0

def movedFirstZ (c : Fin (j - 1 + r - n + 1) → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    Fin r × Fin (n - (j - 1) - 1) → Q.x.K :=
  fun p => ∑ s : Fin r, cMat Q r c p.1 s * (z (s, p.2) - cHat Q r c s * sectionUnipotentRowEntry Q yk p.2)

def movedSecondZ (c : Fin (j - 1 + r - n + 1) → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    Fin r × Fin (n - (j - 1) - 1) → Q.x.K :=
  fun p => z p - cHat Q r c p.1 * sectionUnipotentRowEntry Q yk p.2

theorem columnMove_eq (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    Tm Q c q = (mulColumnUnipotentInv Q c q.1, (q.2.1 + shF Q c q.1 q.2.2.1.1, ((q.2.2.1.1, movedFirstZ Q c q.2.2.1.1 q.2.2.1.2),
      (q.2.2.2.1, movedSecondZ Q c q.2.2.2.1 q.2.2.2.2)))) := rfl

variable {α : Type*} [MeasurableSpace α] {c : α → Fin (j - 1 + r - n + 1) → Q.x.K} (hc : Measurable c)
include hc

theorem measurable_mulColumnUnipotentInv {X : α → Fin (j - r) × Fin r → Q.x.K} (hX : Measurable X) : Measurable fun x => mulColumnUnipotentInv Q (c x) (X x) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun p => Finset.measurable_sum _ fun s _ => ?_
  exact ((measurable_pi_apply _).comp hX).mul ((cMat_meas Q _ _).comp hc.neg)

theorem sh_meas {X : α → Fin (j - r) × Fin r → Q.x.K} (hX : Measurable X) {yk : α → QL.TYk n r j → Q.x.K}
    (hyk : Measurable yk) : Measurable fun x => shF Q (c x) (X x) (yk x) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun p => ?_
  simp only [shF]
  split_ifs
  · refine Measurable.mul (Finset.measurable_sum _ fun s _ => ?_) ((measurable_wB Q _).comp hyk)
    exact ((measurable_pi_apply _).comp hX).mul ((cHat_meas Q _).comp hc)
  · exact measurable_const

theorem measurable_movedFirstZ {yk : α → QL.TYk n r j → Q.x.K} (hyk : Measurable yk) {z : α → Fin r × Fin (n - (j - 1) - 1) → Q.x.K}
    (hz : Measurable z) : Measurable fun x => movedFirstZ Q (c x) (yk x) (z x) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun p => Finset.measurable_sum _ fun s _ => ?_
  refine ((cMat_meas Q _ _).comp hc).mul (Measurable.sub ?_ ?_)
  · exact (measurable_pi_apply _).comp hz
  · exact ((cHat_meas Q _).comp hc).mul ((measurable_wR Q _).comp hyk)

theorem measurable_movedSecondZ {yk : α → QL.TYk n r j → Q.x.K} (hyk : Measurable yk) {z : α → Fin r × Fin (n - (j - 1) - 1) → Q.x.K}
    (hz : Measurable z) : Measurable fun x => movedSecondZ Q (c x) (yk x) (z x) := by
  refine CompatibilityTheory.measurable_pi_lambda _ fun p => Measurable.sub ?_ ?_
  · exact (measurable_pi_apply _).comp hz
  · exact ((cHat_meas Q _).comp hc).mul ((measurable_wR Q _).comp hyk)
omit hc

theorem tmeas : Measurable (Function.uncurry fun (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) => Tm Q c q) := by
  have e : (Function.uncurry fun (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) => Tm Q c q) =
      fun x => (mulColumnUnipotentInv Q x.1 x.2.1, (x.2.2.1 + shF Q x.1 x.2.1 x.2.2.2.1.1,
        ((x.2.2.2.1.1, movedFirstZ Q x.1 x.2.2.2.1.1 x.2.2.2.1.2), (x.2.2.2.2.1, movedSecondZ Q x.1 x.2.2.2.2.1 x.2.2.2.2.2)))) := rfl
  rw [e]
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_)))
  · exact measurable_mulColumnUnipotentInv Q measurable_fst (measurable_fst.comp measurable_snd)
  · exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).add (sh_meas Q measurable_fst
      (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  · exact measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · exact measurable_movedFirstZ Q measurable_fst
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · exact measurable_movedSecondZ Q measurable_fst
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
end

end ArtinGaloisProofs.ColumnMoveIntegrability
