import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.NilpotentRows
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

theorem splitQuotientMeasure_isAddLeftInvariant : Q.splitQuotientMeasure.IsAddLeftInvariant := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  unfold QS.splitQuotientMeasure; infer_instance

theorem dinv : Q.D.dx.IsAddLeftInvariant := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  infer_instance

theorem cMat_meas {a r : ℕ} (i s : Fin r) : Measurable fun c : Fin a → Q.x.K => cMat Q r c i s := by
  simp only [cMat, Matrix.of_apply]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _
  · exact measurable_const

theorem cHat_meas {a r : ℕ} (s : Fin r) : Measurable fun c : Fin a → Q.x.K => cHat Q r c s := by
  simp only [cHat]
  split_ifs
  · exact (measurable_pi_apply _).div_const _
  · exact measurable_const

theorem measurable_splitBlockSectionMatrix_entry {n r j : ℕ} (a b : Fin n) : Measurable fun yk : QL.TYk n r j → Q.x.K => Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) a b := by
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> first | exact measurable_const | exact measurable_pi_apply _

theorem measurable_wR {n r j : ℕ} (t : Fin (n - (j - 1) - 1)) : Measurable fun yk : QL.TYk n r j → Q.x.K => sectionUnipotentRowEntry Q yk t := by
  simp only [sectionUnipotentRowEntry]
  split_ifs
  · exact measurable_splitBlockSectionMatrix_entry Q _ _
  · exact measurable_const

theorem measurable_wB {n r j : ℕ} (b : Fin (n - r)) : Measurable fun yk : QL.TYk n r j → Q.x.K => wB Q yk b := by
  simp only [wB]
  split_ifs
  · exact measurable_splitBlockSectionMatrix_entry Q _ _
  · exact measurable_const

theorem trans_mp {ι K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd₂ K]
    (μ : Measure K) [SigmaFinite μ] [μ.IsAddLeftInvariant] (v : ι → K) :
    MeasurePreserving (fun x => x + v) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) :=
  shear_mp μ (fun _ => False) (fun _ => v) measurable_const (fun _ _ h => h.elim) (fun _ _ _ => rfl)

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem mpX (c : Fin (j - 1 + r - n + 1) → Q.x.K) :
    MeasurePreserving (fun X : Fin (j - r) × Fin r → Q.x.K => fun p : Fin (j - r) × Fin r => ∑ s : Fin r, X (p.1, s) * cMat Q r (-c) s p.2)
      (Measure.pi fun _ => Q.splitQuotientMeasure) (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  have := sigmaFinite_qmeas Q
  have := splitQuotientMeasure_isAddLeftInvariant Q
  have e : (fun X : Fin (j - r) × Fin r → Q.x.K => fun p : Fin (j - r) × Fin r => ∑ s : Fin r, X (p.1, s) * cMat Q r (-c) s p.2) =
      fun X => X + (fun p : Fin (j - r) × Fin r => -∑ s : Fin r, X (p.1, s) * ColumnNilpotentPart Q r c s p.2) := by
    funext X p
    rw [Pi.add_apply, sum_cm, sub_eq_add_neg]
  rw [e]
  refine shear_mp Q.splitQuotientMeasure (fun p : Fin (j - r) × Fin r => p.2.val ≠ j - 1 + r - n + 1) _ ?_ ?_ ?_
  · refine CompatibilityTheory.measurable_pi_lambda _ fun p => ?_
    refine Measurable.neg (Finset.measurable_sum _ fun s _ => ?_)
    exact (measurable_pi_apply _).mul_const _
  · intro X p hp
    simp only [ColumnNilpotentPart, Matrix.of_apply]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [dif_neg (fun h => hp h.2), mul_zero]
  · intro X Y hXY
    funext p
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ColumnNilpotentPart, Matrix.of_apply]
    split_ifs with h
    · rw [hXY (p.1, s) (by dsimp only; omega)]
    · simp

theorem measurePreserving_movedFirstZ (c : Fin (j - 1 + r - n + 1) → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    MeasurePreserving (fun z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K => fun p : Fin r × Fin (n - (j - 1) - 1) =>
        ∑ s : Fin r, cMat Q r c p.1 s * (z (s, p.2) - cHat Q r c s * sectionUnipotentRowEntry Q yk p.2))
      (Measure.pi fun _ => Q.D.dx) (Measure.pi fun _ => Q.D.dx) := by
  have := sigmaFinite_split_dx Q
  have := dinv Q
  set g := fun z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K => fun p : Fin r × Fin (n - (j - 1) - 1) =>
        ∑ s : Fin r, cMat Q r c p.1 s * (z (s, p.2) - cHat Q r c s * sectionUnipotentRowEntry Q yk p.2) with hg
  have e : g = fun z => z + (g z - z) := by funext z; abel
  rw [e]
  have hgz : ∀ z p, g z p = z p - cHat Q r c p.1 * sectionUnipotentRowEntry Q yk p.2 + (if h : p.1.val < j - 1 + r - n + 1 then
      c ⟨p.1.val, h⟩ * (z (⟨j - 1 + r - n + 1, by omega⟩, p.2) - cHat Q r c ⟨j - 1 + r - n + 1, by omega⟩ * sectionUnipotentRowEntry Q yk p.2)
      else 0) := by
    intro z p
    exact sum_cm2 Q h2r hr0 hrj hjn hnj c (fun s => z (s, p.2) - cHat Q r c s * sectionUnipotentRowEntry Q yk p.2) p.1
  refine shear_mp Q.D.dx (fun p : Fin r × Fin (n - (j - 1) - 1) => j - 1 + r - n + 1 ≤ p.1.val) _ ?_ ?_ ?_
  · refine CompatibilityTheory.measurable_pi_lambda _ fun p => ?_
    refine Measurable.sub (Finset.measurable_sum _ fun s _ => ?_) (measurable_pi_apply p)
    exact ((measurable_pi_apply _).sub_const _).const_mul _
  · intro z p hp
    simp only [Pi.sub_apply]
    rw [hgz, dif_neg (by omega), cHat_ge Q c _ hp]
    ring
  · intro z y hzy
    funext p
    simp only [Pi.sub_apply]
    rw [hgz, hgz]
    split_ifs
    · rw [hzy (⟨j - 1 + r - n + 1, by omega⟩, p.2) (le_refl _)]; ring
    · ring
end

end ArtinGaloisProofs.ColumnMoveIntegrability
