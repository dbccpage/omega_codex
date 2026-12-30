import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.FiniteDimensional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Polynomial.PolynomialFunctions
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem poly_inf (V : Subgroup F) {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ}
    (hF : Frame p ρ V H x w) (D D' : Set (ℕ × ℕ)) : BidegreeSpan p ρ V D ⊓ BidegreeSpan p ρ V D' = BidegreeSpan p ρ V (D ∩ D') := by
  obtain ⟨-, -, -, -, -, hind, hq⟩ := hF
  refine le_antisymm ?_ (le_inf (bidegreeSpan_mono p ρ V Set.inter_subset_left) (bidegreeSpan_mono p ρ V Set.inter_subset_right))
  intro h hh
  obtain ⟨Φ, hΦs, hΦ⟩ := (hq D h).1 (Submodule.mem_inf.1 hh).1
  obtain ⟨Φ', hΦs', hΦ'⟩ := (hq D' h).1 (Submodule.mem_inf.1 hh).2
  have e : Φ = Φ' := sub_eq_zero.1 (hind _ fun v => by rw [map_sub, ← hΦ v, ← hΦ' v, sub_self])
  subst e
  exact (hq _ h).2 ⟨Φ, fun s hs => ⟨hΦs s hs, hΦs' s hs⟩, hΦ⟩

theorem poly_fin (V : Subgroup F) {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ}
    (hF : Frame p ρ V H x w) (D : Set (ℕ × ℕ)) (hD : D.Finite) : FiniteDimensional ℂ_[p] (BidegreeSpan p ρ V D) := by
  obtain ⟨-, -, -, -, -, -, hq⟩ := hF
  obtain ⟨M, hM⟩ := (hD.image fun d => d.1 + d.2).bddAbove
  let S : Set (Fin R →₀ ℕ) := Set.Iic (Finsupp.equivFunOnFinite.symm fun _ => M)
  have hS : S.Finite := Set.finite_Iic _
  let mo : (Fin R →₀ ℕ) → V → ℂ_[p] := fun s v => MvPolynomial.eval (fun i => x i v) (MvPolynomial.monomial s 1)
  have hle : BidegreeSpan p ρ V D ≤ Submodule.span ℂ_[p] (mo '' S) := by
    intro h hh
    obtain ⟨Φ, hΦs, hΦ⟩ := (hq D h).1 hh
    have e : h = ∑ s ∈ Φ.support, Φ.coeff s • mo s := by
      funext v
      rw [hΦ v, Finset.sum_apply]
      simp [mo, MvPolynomial.eval_monomial]
      exact MvPolynomial.eval_eq' _ _
    rw [e]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩)
    have hb : (exponentBidegree w s).1 + (exponentBidegree w s).2 ≤ M := hM ⟨_, hΦs s hs, rfl⟩
    rw [bdeg_fst_add_snd_eq_sum] at hb
    show s ≤ _
    intro i
    refine le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)) (le_trans hb (le_of_eq ?_))
    rfl
  have := FiniteDimensional.span_of_finite ℂ_[p] (hS.image mo)
  exact Submodule.finiteDimensional_of_le hle

end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
