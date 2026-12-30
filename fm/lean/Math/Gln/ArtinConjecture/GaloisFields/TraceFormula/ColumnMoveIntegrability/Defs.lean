import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.Shear
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnMove
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

instance localFieldBorelSpace (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

def sectionUnipotentRowEntry {n r j : ℕ} (yk : QL.TYk n r j → Q.x.K) (t : Fin (n - (j - 1) - 1)) : Q.x.K :=
  if h : j + t.val < n then Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) ⟨j, by omega⟩ ⟨j + t.val, h⟩ else 0

def wB {n r j : ℕ} (yk : QL.TYk n r j → Q.x.K) (b : Fin (n - r)) : Q.x.K :=
  if h : j < n ∧ r + b.val < n then Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) ⟨j, h.1⟩ ⟨r + b.val, h.2⟩ else 0

def Tm {n r j : ℕ} (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) : MixedParameterSpace Q n r j :=
  (fun p => ∑ s : Fin r, q.1 (p.1, s) * cMat Q r (-c) s p.2,
   (fun p => q.2.1 p + (if h : p.1.1.val < j - r then
      (∑ s : Fin r, q.1 (⟨p.1.1.val, h⟩, s) * cHat Q r c s) * wB Q q.2.2.1.1 p.1.2 else 0),
    ((q.2.2.1.1, fun p => ∑ s : Fin r, cMat Q r c p.1 s * (q.2.2.1.2 (s, p.2) - cHat Q r c s * sectionUnipotentRowEntry Q q.2.2.1.1 p.2)),
     (q.2.2.2.1, fun p => q.2.2.2.2 p - cHat Q r c p.1 * sectionUnipotentRowEntry Q q.2.2.2.1 p.2))))

theorem sigmaFinite_split_dx : SigmaFinite Q.D.dx := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  infer_instance

theorem sigmaFinite_qmeas : SigmaFinite Q.splitQuotientMeasure := by
  have := sigmaFinite_split_dx Q
  exact SMul.sigmaFinite (μ := Q.D.dx) (Real.toNNReal _)

theorem sFinite_mixedMeasure {n r j : ℕ} : SFinite (MixedParameterMeasure Q n r j) := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : SigmaFinite Q.splitQuotientMeasure := sigmaFinite_qmeas Q
  have : SigmaFinite (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : QL.TYk n r j => Q.D.dx) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin (j - r) × Fin r => Q.splitQuotientMeasure) := inferInstance
  have : SFinite ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)) := inferInstance
  have : SFinite (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx))) := inferInstance
  have : SFinite ((Measure.pi fun _ : QL.TYd n r j => Q.splitQuotientMeasure).prod (((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)).prod ((Measure.pi fun _ : QL.TYk n r j => Q.D.dx).prod
    (Measure.pi fun _ : Fin r × Fin (n - (j - 1) - 1) => Q.D.dx)))) := inferInstance
  unfold MixedParameterMeasure
  infer_instance

end ArtinGaloisProofs.ColumnMoveIntegrability
