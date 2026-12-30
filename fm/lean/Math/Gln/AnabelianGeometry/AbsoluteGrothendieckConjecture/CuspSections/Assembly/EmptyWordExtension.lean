import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LengthTwoTensors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LetterCoefficient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.ProvedStatements
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def extendZeroEmptyWord {R : ℕ} (u : nonemptyWordLe R 2 → ℂ_[p]) : W0 R 2 → ℂ_[p] := fun w =>
  if h : 1 ≤ w.1.length then u ⟨w.1, h, w.2⟩ else 0

theorem extendZeroEmptyWord_nonempty {R : ℕ} (u : nonemptyWordLe R 2 → ℂ_[p]) (j : nonemptyWordLe R 2) : extendZeroEmptyWord p u (topInc j) = u j :=
  dif_pos j.2.1

theorem extendZeroEmptyWord_emptyWord {R : ℕ} (u : nonemptyWordLe R 2 → ℂ_[p]) : extendZeroEmptyWord p u emptyWord = 0 := by simp [extendZeroEmptyWord]

theorem series_ext_emptyWord_nonempty {R : ℕ} {u v : W0 R 2 → ℂ_[p]} (h0 : u emptyWord = v emptyWord)
    (h : ∀ j, u (topInc j) = v (topInc j)) : u = v := by
  funext w
  rcases w with ⟨_ | ⟨a, t⟩, hw⟩
  · exact h0
  · exact h ⟨a :: t, by simp, hw⟩

theorem derivativeDiagonalisableLengthTwo_of_basic (hBAS : BasicProperties₂ p) : DerivativeDiagonalisableLengthTwo p := by
  classical
  intro H V _ _ _ _ _ _ ρ g m α β x e hP μ hμ Θ hΘ
  have hB := basis_hypothesis_of_presentation_hypothesis p (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis p) hP
  obtain ⟨A, hA⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusCoordRepAnyBasis_holds p H V ρ _ _ hB μ hμ 2
  obtain ⟨H2, ho2, -, Θ', hΘ', ⟨N, E, k, hE, hsp⟩, hd⟩ := diagonalisableIntegerLengthTwo_holds p H V ρ g m α β x e hP μ hμ A hA
  have happ := top_bridge p hμ hA ho2 hΘ' hΘ
  have hb := hBAS H V ρ _ _ μ hμ
  constructor
  · convert hd using 1
    funext i j
    have h1 := congrFun (happ (Pi.single (topInc (wordOfLetter j)) 1)) (wordOfLetter i)
    rw [top_app_single] at h1
    refine Eq.trans h1.symm ?_
    rw [show (fun j' => (Pi.single (topInc (wordOfLetter j)) (1 : ℂ_[p]) : W0 (g * 2 + m) 2 → ℂ_[p]) (topInc j')) =
      Pi.single (wordOfLetter j) 1 from by
        funext j'; simp only [Pi.single_apply, topInc, Subtype.ext_iff], top_app_single]
    rfl
  · apply isDiagonalisableIntEigen_of_span_eq_top
    rw [eq_top_iff]
    intro v _
    obtain ⟨t, ht⟩ := hsp fun j => v (topInc j)
    have hv : v = v emptyWord • truncOne + ∑ l, t l • extendZeroEmptyWord p (E l) := by
      refine series_ext_emptyWord_nonempty p (by simp [truncOne, Finset.sum_apply, extendZeroEmptyWord_emptyWord]) fun j => ?_
      have h1 : (topInc j).1 ≠ [] := by
        intro h
        have h2 := j.2.1
        rw [show j.1 = [] from h] at h2
        simp at h2
      simp only [Pi.add_apply, Pi.smul_apply, truncOne, if_neg h1, smul_zero, zero_add, Finset.sum_apply,
        extendZeroEmptyWord_nonempty]
      simpa [Finset.sum_apply] using congrFun ht j
    rw [hv]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_⟩))
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, ?_⟩))
    · have h2 := hb.2.2.1 2 _ _ _ hΘ 1 (top_near_all p hB.2.1 fun σ => by simp)
      rw [magnusTruncation_one p hμ] at h2
      rw [h2]; simp
    · refine series_ext_emptyWord_nonempty p (by rw [hb.2.1 2 _ _ _ hΘ]; simp [extendZeroEmptyWord_emptyWord]) fun j => ?_
      have h2 := congrFun (happ (extendZeroEmptyWord p (E l))) j
      simp only [extendZeroEmptyWord_nonempty] at h2
      rw [← h2, show (fun j => E l j) = E l from rfl, hE]
      simp [extendZeroEmptyWord_nonempty]

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
