import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.LocalPrimitive.ClosedForm

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

open Abel.ClosedFormPrimitive.ClosedForm in
theorem Abel.localPrim_proof [UptoEnergy] : LocalPrim := by
  intro S a b ψ c r hcl hψ
  have hA : ContDiffOn ℝ ∞ (S.pull 1 0 a ψ) (ball c r) := fun z hz =>
    ((hψ.smoothAt_iff hz).1 (hcl.1 (ψ z))).self_of_nhds.contDiffWithinAt
  have hB : ContDiffOn ℝ ∞ (S.pull 0 1 b ψ) (ball c r) := fun z hz =>
    ((hψ.smoothAt_iff hz).1 (hcl.2.1 (ψ z))).self_of_nhds.contDiffWithinAt
  have hd : ∀ z ∈ ball c r, dzBar (S.pull 1 0 a ψ) z = dz (S.pull 0 1 b ψ) z := fun z hz => by
    rw [← hψ.pull_delBar hz, ← hψ.pull_del hz, hcl.2.2]
  obtain ⟨F, hF, hF'⟩ := exists_primitive hA hB hd
  exact ⟨F, hF, fun z hz => ⟨(hF' z hz).1, (hF' z hz).2.1, fun w hw => (hF' z hz).2.2 w hw⟩⟩

end AbcNumberFields.Torelli
