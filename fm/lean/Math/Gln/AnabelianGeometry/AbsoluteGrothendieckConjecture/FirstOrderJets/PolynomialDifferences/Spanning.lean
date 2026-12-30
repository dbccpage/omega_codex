import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.WeightSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.ThirdStep
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem spanned_polynomial_differences (hS : EigenSpanSpannedByWeightVectors p) (hF : PolyDifferenceFiniteDim p) (hG : GaloisActionStep p) (hL : DirectionalLeibnizRule p) (hQ : BidegreeSpanBasicFacts p)
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hC : Ctx p ρ)
    (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T) (V : Subgroup F) (hV : V.Normal)
    (hVo : IsOpen (V : Set F)) (j n : ℕ) (D : Set (ℕ × ℕ)) (hD : D ⊆ TotalDegreeBelow j)
    (hP : ∀ f ∈ CuspQuotientBidegreeFunctionals p ρ V D, PP T n f = 0) : Spd p ρ (CuspQuotientBidegreeFunctionals p ρ V D) := by
  obtain ⟨R, w, L, -, hLa, -, -⟩ := hL H0 F ρ hC T hT V hV hVo j
  obtain ⟨-, -, -, -, -, -, -, -, polarization_condition, hsub⟩ := hQ H0 F ρ hC V hV hVo
  obtain ⟨S, hS0⟩ := hsub D
  have hm : ∀ f, f ∈ S ↔ f ∈ CuspQuotientBidegreeFunctionals p ρ V D := fun f => by rw [← hS0]; rfl
  obtain ⟨hfn, S1, hS1, hS1e⟩ := hF H0 F ρ hC T hT V hV hVo (j + 1)
  have hP1 : ∀ f ∈ S, f ∈ Pol p V (j + 1) := fun f hf => polarization_condition j (polyDifference_subset_of_subset p ρ V hD ((hm f).1 hf))
  have hle : S ≤ S1 := fun f hf => by
    have := hP1 f hf
    rw [← hS1e] at this
    exact this
  have hfd : FiniteDimensional ℂ_[p] S := Submodule.finiteDimensional_of_le hle
  obtain ⟨H, hHo, hH0, hst⟩ := hG H0 F ρ hC V hV hVo
  obtain ⟨H', hH'o, hH', hsp⟩ := hS hC.1.1 F (ac p ρ) T hT S H hHo hfd (fun f hf => (hfn f (hP1 f hf)).1)
    (fun σ hσ f hf => (hm _).2 (hst D σ hσ f ((hm f).1 hf)))
    ((semisimpleFallingFactorialCriterion_holds ℂ_[p] _ T n).2 S (fun f hf => (hm _).2 (hLa D hD f ((hm f).1 hf)).1)
      fun f hf => hP f ((hm f).1 hf))
  refine ⟨H', hH'o, hH'.trans hH0, fun f hf => Submodule.span_mono ?_ (hsp f ((hm f).2 hf))⟩
  rintro f' ⟨h1, k, hk⟩
  refine ⟨(hm f').1 h1, k, fun σ hσ y => ?_⟩
  have := hk σ hσ y
  rwa [ac, dif_pos σ.2] at this

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
