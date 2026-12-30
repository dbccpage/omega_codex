import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.LargerGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement


namespace AbsoluteGrothendieck.W82.BranchPointDeduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem classesOverCappedCusp_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : ClassesOverCappedCuspAtEveryPrime p := by
  intro X A c0 c t hat hne
  obtain ⟨N0, hN0, h1⟩ := h.c7p X A c0 c t hat hne
  refine ⟨N0, hN0, fun U hU hle => ?_⟩
  obtain ⟨y, M, z, q, f, α, H, a1, a2, a3, a4, a6, a7, a8, a9, -, a11, a12, -, a14⟩ := h1 U hU hle
  refine ⟨y, M, z, ⟨hU, a1, a3, a2, by simpa using (a6 1 U.one_mem).2⟩, a4, a6, a7,
    ⟨α 0, H, ?_, (a12 0).1⟩, fun x hx he => ?_⟩
  · have h2 : CuspCocycleIsCoboundaryAtEveryPrime z (f 0 * y * (f 0)⁻¹) (α 0) H := ⟨a11, (a12 0).2⟩
    simpa [a8] using h2
  · obtain ⟨i, hi⟩ := a14 x hx he
    exact ⟨f i, a9 i, α i, H, ⟨a11, (a12 i).2⟩, (a12 i).1, hi⟩

theorem pointClassEigensectionValues_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : PointClassEigensectionValuesAtEveryPrime p := by
  intro X A T M z g B U io h1 h2 h3 h4 h5 h6 h7
  obtain ⟨x, q, a1, a2, a3, a4⟩ := h.c3 X A T M z g B U io h1 h2 h3 h4 h5 h6 h7
  refine ⟨x, q, h7, a1, a2, a3, fun k => ?_, a4⟩
  obtain ⟨w, hw, hw2⟩ := h.c3y X A T M z g B U io x q h1 h2 h3 h4 h5 h7 ⟨a1, a2, a3, a4⟩ k
  refine ⟨w, hw, fun i => ?_⟩
  have := hw2 i
  rw [a3] at this
  simpa [L1.yBAtEveryPrime] using this
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem weightOneForm_conj_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {v y : X.F} (hv : v ∈ V) (hy : y ∈ V) :
    w (v⁻¹ * y * v) = w y := by
  have h1 := hw.2.1 v hv (v⁻¹ * y * v) (V.mul_mem (V.mul_mem (V.inv_mem hv) hy) hv)
  have h2 := hw.2.1 y hy v hv
  rw [show v * (v⁻¹ * y * v) = y * v by group, h2] at h1
  linear_combination -h1

theorem weightOneForm_pow_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {y : X.F} (hy : y ∈ V) (k : ℕ) :
    w (y ^ k) = k * w y := by
  induction k with
  | zero =>
    have := hw.2.1 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    simpa using left_eq_add.mp this
  | succ k ih => rw [pow_succ, hw.2.1 _ (V.pow_mem hy k) y hy, ih]; push_cast; ring

theorem lead_of_lead_pow_of_le₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK) {W W' : Subgroup X.F} (hW : IsOpen (W : Set X.F))
    (hW' : IsOpen (W' : Set X.F)) (hle : W' ≤ W) {y : X.F} (hy : y ∈ W) {k : ℕ} (hk : 0 < k)
    (hl : LeadAtEveryPrime T.toPre0AtEveryPrime O W' (y ^ k)) : LeadAtEveryPrime T.toPre0AtEveryPrime O W y := by
  intro w hw w' hw' g g' hg hg' h0 h1
  obtain ⟨a1, a2⟩ := characterDifferential_restrict_atEveryPrime h.h.gal h.h.om T hW hw hg hW' hle
  obtain ⟨b1, b2⟩ := characterDifferential_restrict_atEveryPrime h.h.gal h.h.om T hW hw' hg' hW' hle
  refine hl w a1 w' b1 g g' a2 b2 (by rw [weightOneForm_pow_atEveryPrime hw hy, h0, mul_zero]) ?_
  rw [weightOneForm_pow_atEveryPrime hw' hy]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') h1

end

end AbsoluteGrothendieck.W82.BranchPointDeduction
