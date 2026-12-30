import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.DegreeBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Polynomial.Restriction
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] [IsTopologicalGroup F] {H0 : Subgroup (padicInertiaSubgroup p)}
  (ρ : H0 →* MulAut F)

theorem extension_mem_pol_of_bidegreeSpan (V : Subgroup F) (hV : IsOpen (V : Set F)) (j : ℕ) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeSpan p ρ V (TotalDegreeBelow j)) (q : F) : xt p V q h ∈ Pol p V j := by
  refine ⟨continuous_extendByZero p V hV q (continuous_of_mem_bidegreeSpan p ρ V _ hh), fun l hl hlen y => ?_⟩
  obtain ⟨l', rfl⟩ := poly_lift V l hl
  have hlen' : l'.length = j := by simpa using hlen
  by_cases hy : y * q⁻¹ ∈ V
  · rw [poly_dif_congr V l' _ (fun w => h (w * ⟨y * q⁻¹, hy⟩)) ?_]
    · exact iterated_difference_bidegreeSpan_eq_zero p ρ V j _ (translate_mem_bidegreeSpan_of_isLowerSet p ρ V _ (isLowerSet_totalDegreeBelow j) hh _) l' hlen'
    · intro w
      have hw : (w : F) * y * q⁻¹ ∈ V := by simpa [mul_assoc] using V.mul_mem w.2 hy
      simp only [xt]; rw [dif_pos hw]; congr 1; ext; simp [mul_assoc]
  · rw [poly_dif_congr V l' _ (fun _ => (0 : ℂ_[p])) ?_]
    · exact poly_dif_zero l'
    · intro w; simp only [xt]; rw [dif_neg]; intro hw; apply hy
      have := V.mul_mem (V.inv_mem w.2) hw
      simpa [mul_assoc] using this

theorem polyDifference_subset_pol_succ (V : Subgroup F) (j : ℕ) : CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j) ⊆ Pol p V (j + 1) := by
  intro f hf
  refine ⟨hf.1, fun l hl hlen y => ?_⟩
  rcases List.eq_nil_or_concat l with rfl | ⟨l0, v, rfl⟩
  · simp at hlen
  simp only [List.concat_eq_append] at hl hlen ⊢
  have hv : v ∈ V := hl v (by simp)
  rw [poly_dif_concat, ← poly_dif_sub]
  obtain ⟨l', rfl⟩ := poly_lift V l0 (fun w hw => hl w (by simp [hw]))
  have hlen' : l'.length = j := by simpa using hlen
  rw [poly_dif_congr V l' _ (dy p V f (v * y) - dy p V f y) ?_]
  · exact iterated_difference_bidegreeSpan_eq_zero p ρ V j _ (sub_mem (hf.2.2 _) (hf.2.2 _)) l' hlen'
  · intro w; simp only [dy, Pi.sub_apply, mul_assoc]; ring

end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
