import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Tower.DecompositionIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

def congruenceKernelSubgroupAtEveryPrime (V : Subgroup X.F) {h : ℕ} (P : X.F → Fin h → ℤ_[p]) (hP : ∀ i, IsHom p V fun v => P v i) (k : ℕ) :
    Subgroup X.F where
  carrier := {v | v ∈ V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ P v i}
  mul_mem' := fun {v w} hv hw => ⟨V.mul_mem hv.1 hw.1, fun i => by
    have h1 : P (v * w) i = P v i + P w i := (hP i).2 v hv.1 w hw.1
    rw [h1]; exact dvd_add (hv.2 i) (hw.2 i)⟩
  one_mem' := ⟨V.one_mem, fun i => by
    have h1 := (hP i).2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at h1
    have h0 : P 1 i = 0 := by linear_combination -h1
    rw [h0]; exact dvd_zero _⟩
  inv_mem' := fun {v} hv => ⟨V.inv_mem hv.1, fun i => by
    have h1 := (hP i).2 v⁻¹ (V.inv_mem hv.1) v hv.1
    have h2 := (hP i).2 1 V.one_mem 1 V.one_mem
    rw [inv_mul_cancel] at h1
    rw [mul_one] at h2
    have h0 : P v⁻¹ i = - P v i := by linear_combination -h1 - h2
    rw [h0]; exact (dvd_neg).2 (hv.2 i)⟩

theorem tw_congruenceKernelSubgroup_open_atEveryPrime (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {h : ℕ} (P : X.F → Fin h → ℤ_[p])
    (hP : ∀ i, IsHom p V fun v => P v i) (k : ℕ) : IsOpen (congruenceKernelSubgroupAtEveryPrime V P hP k : Set X.F) := by
  have he : (congruenceKernelSubgroupAtEveryPrime V P hP k : Set X.F) =
      (V : Set X.F) ∩ ⋂ i, ((V : Set X.F) ∩ (fun v => P v i) ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => ⟨h1, h2 i⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => (h2 i).2⟩
  rw [he]
  exact hV.inter (isOpen_iInter_of_finite fun i => (hP i).1.isOpen_inter_preimage hV (tw_open_dvd k))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw

end
