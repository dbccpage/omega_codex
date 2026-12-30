import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.SupportDescription
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Frame.Monomials
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Pointwise

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem mem_bidegreeSpan_iff_exists_mvPolynomial {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} (x : Fin R → V → ℂ_[p])
    (w : Fin R → ℕ) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0)
    (hx : ∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i)) (hkl : ∀ i, KillsInterCuspSubgroup V (x i))
    (hHw : ∀ k : ℕ, ∀ φ ∈ WeightHomsKillingCusps p ρ V (k : ℤ), ∃ a : Fin R → ℂ_[p], (∀ i, w i ≠ k → a i = 0) ∧
      φ = ∑ i, a i • x i)
    (D : Set (ℕ × ℕ)) (h : V → ℂ_[p]) :
    h ∈ BidegreeSpan p ρ V D ↔ ∃ Φ : MvPolynomial (Fin R) ℂ_[p],
      (∀ s ∈ Φ.support, exponentBidegree w s ∈ D) ∧ ∀ v : V, h v = MvPolynomial.eval (fun i => x i v) Φ := by
  classical
  constructor
  · intro hh
    induction hh using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩ := hg
      obtain ⟨Φ0, hs0, he0⟩ := frame_list p ρ x w 0 (hHw 0) l0 hl0
      obtain ⟨Φ1, hs1, he1⟩ := frame_list p ρ x w 1 (hHw 1) l1 hl1
      refine ⟨Φ0 * Φ1, fun s hs => ?_, fun v => ?_⟩
      · obtain ⟨s0, hs0', s1, hs1', rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
        rw [bdeg_add₂, hs0 s0 hs0', hs1 s1 hs1', h0, h1]
        simpa [frame_e] using hd
      · rw [Pi.mul_apply, he0, he1, MvPolynomial.eval_mul]
    | zero => exact ⟨0, by simp, fun v => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨Φ, hΦs, hΦe⟩ := hf
      obtain ⟨Ψ, hΨs, hΨe⟩ := hg
      refine ⟨Φ + Ψ, fun s hs => ?_, fun v => by simp [hΦe, hΨe]⟩
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h' | h'
      · exact hΦs s h'
      · exact hΨs s h'
    | smul c f _ hf =>
      obtain ⟨Φ, hΦs, hΦe⟩ := hf
      exact ⟨c • Φ, fun s hs => hΦs s (MvPolynomial.support_smul hs), fun v => by simp [hΦe]⟩
  · rintro ⟨Φ, hΦs, hΦe⟩
    have : h = ∑ s ∈ Φ.support, Φ.coeff s • fun v : V => ∏ i, x i v ^ s i := by
      funext v; rw [hΦe, MvPolynomial.eval_eq']; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨exponentBidegree w s, hΦs s hs, frame_mon p ρ x w hHo hH0 hx hkl s⟩)
end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
