import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.RightSide
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.SliceSum
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.WeightedIntegrability
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.LeftSide
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem main (habs : SplitWeightedAbsConvergent (F := F) (k := k)) (hpt : SplitPointwiseUnfolding (F := F) (k := k)) : SplitUnfoldingUnitary (F := F) (k := k) := by
  intro G m r' _ hmr Q a εf rr hL hK hKy
  obtain ⟨M₀, hM⟩ := habs G m r' hmr Q hK hKy
  refine ⟨cc G m r', M₀, fun ω Φ hΦ hU σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ W₁ hW₁ W₂ hW₂ s hs => ?_⟩
  have hB : UnfoldingAbsoluteIntegral Q m r' Φ W₁ W₂ s < ⊤ := hM ω Φ hΦ hU σ₁ σ₂ hg₁ hg₂ he₁ he₂ W₁ hW₁ W₂ hW₂ s hs
  have hR := integrable_unfoldedIwasawaIntegrand Q m r' hmr hK hΦ hW₁ hW₂ s hB
  obtain ⟨hLi, hLe⟩ := lhs_eq hpt Q m r' hmr hK hKy hΦ hc₁ hc₂ hW₁ hW₂ s hB hR
  obtain ⟨hzi, hze⟩ := rhs_eq Q (m + 1) r' Φ W₁ W₂ s hK hR
  obtain ⟨hti, hsum⟩ := slice_sum Q (m + 1) (r' + 1) Φ W₁ W₂ s hLi
  refine ⟨∫ w, SplitUnfoldingIntegrand₂ Q (m + 1) (r' + 1) Φ W₁ W₂ s (fun _ => True) w ∂μΩ Q (r' + 1), ?_, hzi, ?_⟩
  · have e : (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W₁ W₂ s) =
        fun t : ℤ => ∫ w, SplitUnfoldingIntegrand₂ Q (m + 1) (r' + 1) Φ W₁ W₂ s (· = (Q.x.q : ℝ) ^ t) w ∂μΩ Q (r' + 1) :=
      funext fun t => slice_eq Q (m + 1) (r' + 1) Φ t W₁ W₂ s hK (hti t)
    rw [e]
    exact hsum
  · rw [hLe, ← hze]
    rfl

end ArtinGaloisProofs.SplitUnfoldingIwasawa

theorem ArtinGalois.EllipticWhittakerLocal.splitUnfoldingOfWeightedConvergent_holds : ArtinGalois.EllipticWhittakerLocal.SplitUnfoldingOfWeightedConvergent := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitUnfoldingOfWeightedConvergent
  intro F k _ _ _ _ _ habs hpt
  exact ArtinGaloisProofs.SplitUnfoldingIwasawa.main habs hpt

end
