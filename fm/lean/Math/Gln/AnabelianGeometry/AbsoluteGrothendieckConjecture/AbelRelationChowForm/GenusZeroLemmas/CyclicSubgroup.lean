import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.CuspCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.SeparationOnLines

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem isHom_map_pow {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (z : F) (m : ℕ) : l (z ^ m) = m * l z := by
  obtain ⟨-, ha⟩ := AbsoluteGrothendieck.DeterminantFactorization.De.continuous_and_map_mul_of_isHom_top hl
  have h1 : l 1 = 0 := by have h := ha 1 1; rw [mul_one] at h; linear_combination -h
  induction m with
  | zero => simp [h1]
  | succ m ih => rw [pow_succ, ha, ih]; push_cast; ring

theorem isHom_eq_zero_on_cyc {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) {z0 : F} (h0 : l z0 = 0) :
    ∀ z ∈ Cyc z0, l z = 0 := by
  obtain ⟨hc, ha⟩ := AbsoluteGrothendieck.DeterminantFactorization.De.continuous_and_map_mul_of_isHom_top hl
  have h1 : l 1 = 0 := by have h := ha 1 1; rw [mul_one] at h; linear_combination -h
  have hinv : ∀ z, l z⁻¹ = -l z := fun z => by
    have h := ha z z⁻¹; rw [mul_inv_cancel, h1] at h; linear_combination -h
  have hz : ∀ k : ℤ, l (z0 ^ k) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [h1]
    | succ k ih => rw [zpow_add_one, ha, ih, h0, add_zero]
    | pred k ih => rw [zpow_sub_one, ha, ih, hinv, h0, neg_zero, add_zero]
  intro z hz'
  have hS : IsClosed {w : F | l w = 0} := isClosed_eq hc continuous_const
  have hsub : (Subgroup.zpowers z0 : Set F) ⊆ {w | l w = 0} := by
    intro w hw
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
    exact hz k
  have hmem : z ∈ closure (Subgroup.zpowers z0 : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hz'
  exact closure_minimal hsub hS hmem

theorem self_mem_cyc₂ (z : F) : z ∈ Cyc z :=
  (Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers z)

end

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
