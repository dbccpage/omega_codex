import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.Eigenvectors


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eigenSpan_spanned_by_weight_vectors_of_atEveryPrime (hR : ReductionProperty p) : EigenSpanSpannedByWeightVectorsAtEveryPrime p := by
  intro hp X a T hT S H hH hfin hSF hst hEg
  classical
  let E : Set (X → ℂ_[p]) := {g | g ∈ (S : Set (X → ℂ_[p])) ∧ ∃ k : ℤ, T g = (k : ℂ_[p]) • g}
  have hA : ∀ g : E, ∃ G : Subgroup (padicInertiaSubgroup p), IsOpen (G : Set (padicInertiaSubgroup p)) ∧ G ≤ H ∧
      g.1 ∈ Submodule.span ℂ_[p] {f' | f' ∈ S ∧ ∃ k, WtA p a G k f'} := fun g => by
    obtain ⟨hgS, k, hk⟩ := g.2
    exact eigenvector_mem_span_weightVectors_atEveryPrime p hp hR a T hT S H hH hSF hst g.1 hgS k hk
  choose G hGo _ hGs using hA
  obtain ⟨b, hbE, hbsp, hbli⟩ := exists_linearIndependent ℂ_[p] E
  have hfinb : Finite b := by
    have hli : LinearIndependent ℂ_[p] (fun x : b => (⟨x.1, (hbE x.2).1⟩ : S)) :=
      LinearIndependent.of_comp S.subtype hbli
    exact hli.finite_of_isNoetherian
  refine ⟨H ⊓ ⨅ x : b, G ⟨x.1, hbE x.2⟩, ?_, inf_le_left, fun f hf => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH.inter (isOpen_iInter_of_finite fun x => hGo _)
  · have hf' : f ∈ Submodule.span ℂ_[p] b := by rw [hbsp]; exact hEg hf
    refine Submodule.span_le.2 ?_ hf'
    intro x hx
    refine Submodule.span_mono ?_ (hGs ⟨x, hbE hx⟩)
    rintro f' ⟨hf'S, k, hk⟩
    exact ⟨hf'S, k, fun σ hσ y =>
      hk σ ((Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hσ).2) ⟨x, hx⟩) y⟩
