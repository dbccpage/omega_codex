import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.DifferenceOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Polynomial.MonomialDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.Differences
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem difference_mem_bidegreeSpan_lt (V : Subgroup F) (D : Set (ℕ × ℕ)) {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V D) (u : V) :
    (fun v => h (v * u) - h v) ∈ BidegreeSpan p ρ V {d' | ∃ d ∈ D, d' < d} := by
  have : BidegreeSpan p ρ V D ≤ (BidegreeSpan p ρ V {d' | ∃ d ∈ D, d' < d}).comap (poly_del p V u) := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine bidegreeSpan_mono p ρ V ?_ (poly_mon_diff p ρ V l0 l1 hl0 hl1 u)
    intro d' hd'; exact ⟨d, hd, (show (l0.length, l1.length) = d from Prod.ext h0 h1) ▸ hd'⟩
  exact this hh

theorem bidegreeSpan_apply_mul_comm (V : Subgroup F) (D : Set (ℕ × ℕ)) {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V D) :
    ∀ a b, h (a * b) = h (b * a) := by
  have : BidegreeSpan p ρ V D ≤ poly_cm p V := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩ a b
    simp only [Pi.mul_apply,
      poly_list_cm p V l0 (fun φ h => poly_hom_cm p V (isHom_of_mem_weightHomsKillingCusps p ρ V (hl0 φ h))) a b,
      poly_list_cm p V l1 (fun φ h => poly_hom_cm p V (isHom_of_mem_weightHomsKillingCusps p ρ V (hl1 φ h))) a b]
  exact this hh

theorem translate_mem_bidegreeSpan_of_isLowerSet (V : Subgroup F) (D : Set (ℕ × ℕ)) (hD : IsLowerSet D) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeSpan p ρ V D) (u : V) : (fun v => h (v * u)) ∈ BidegreeSpan p ρ V D := by
  have e : (fun v => h (v * u)) = h + (fun v => h (v * u) - h v) := by funext v; simp
  rw [e]
  refine add_mem hh (bidegreeSpan_mono p ρ V ?_ (difference_mem_bidegreeSpan_lt p ρ V D hh u))
  rintro d' ⟨d, hd, hlt⟩; exact hD hlt.le hd

theorem iterated_difference_bidegreeSpan_eq_zero (V : Subgroup F) (j : ℕ) :
    ∀ h ∈ BidegreeSpan p ρ V (TotalDegreeBelow j), ∀ l : List V, l.length = j → dif l h = 0 := by
  induction j with
  | zero =>
    intro h hh l hl
    have e : BidegreeSpan p ρ V (TotalDegreeBelow 0) = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro g ⟨d, hd, -⟩; simp [TotalDegreeBelow] at hd
    rw [e, Submodule.mem_bot] at hh
    rw [List.length_eq_zero_iff.1 hl, hh]; rfl
  | succ j ih =>
    intro h hh l hl
    obtain _ | ⟨v, l⟩ := l
    · simp at hl
    · show dif l _ = 0
      refine ih _ ?_ l (by simpa using hl)
      have e : (fun y => h (v * y) - h y) = (fun y => h (y * v) - h y) := by
        funext y; rw [bidegreeSpan_apply_mul_comm p ρ V _ hh]
      rw [e]
      refine bidegreeSpan_mono p ρ V ?_ (difference_mem_bidegreeSpan_lt p ρ V _ hh v)
      rintro d' ⟨d, hd, hlt⟩; simp only [TotalDegreeBelow, Set.mem_setOf_eq] at hd ⊢; have := poly_lt_sum hlt; omega

end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
