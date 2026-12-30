import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.DefsKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kd ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem boundedMeasurable_star₂ {X : Type} [MeasurableSpace X] {m : X → ℂ} (h : IsBoundedMeasurable₃ m) : IsBoundedMeasurable₃ (star m) := by
  obtain ⟨hm, B, hB⟩ := h
  exact ⟨continuous_star.measurable.comp hm, B, fun x => by simpa using hB x⟩

theorem indicatorNeZero_boundedMeasurable {k : Type} [Field k] [NumberField k] (F : Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) : IsBoundedMeasurable₃ (indicatorNeZero F) := by
  refine ⟨?_, 1, fun x => ?_⟩
  · have hs : MeasurableSet {x | F x = 0} := hF.1 (measurableSet_singleton 0)
    exact Measurable.piecewise hs measurable_const measurable_const
  · unfold indicatorNeZero; split_ifs <;> simp

section
variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k] {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)}
  {Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z} {Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z}

theorem phi_adj (hC : IsCalc Z Sg Φ Rop) {G : Dat k → ℂ} (hG : IsBoundedMeasurable₃ G) (a b : FundamentalDomainL2 Z) :
    inner ℂ (Φ (star G) a) b = inner ℂ a (Φ G b) := by
  rw [hC.2.1 G hG, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem phi_comm (hC : IsCalc Z Sg Φ Rop) {G G' : Dat k → ℂ} (hG : IsBoundedMeasurable₃ G) (hG' : IsBoundedMeasurable₃ G') : Commute (Φ G) (Φ G') := by
  show Φ G * Φ G' = Φ G' * Φ G
  rw [← hC.1 G G' hG hG', ← hC.1 G' G hG' hG, mul_comm]
end

theorem existsJointSpectralRepresentation_of (hR : SmoothingAdjointOnSphericalClosure) (hP : SymmetricOperatorSpectralRep) : ExistsJointSpectralRepresentation := by
  intro hSp hSat hSp2 hKer hAp hUni k _ _ _ r Z hr Sg n m β hmβ Φ Rop hC hInv u hu
  have hRW := fun i => hR hAp hUni k r Z hr Sg Φ Rop hC (β i) (hmβ i).2
  have hRW' := fun i => hR hAp hUni k r Z hr Sg Φ Rop hC _ (hRW i).1
  have hss : ∀ i, (fun g => star (star (β i g⁻¹⁻¹))) = β i := fun i => funext fun g => by simp
  set W := SphericalClosedSpan Z Sg
  set N := KdN Z Φ Rop m β with hNdef
  set N' : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z := ∑ j, Rop (fun g => star (β j g⁻¹)) ∘L Φ (star (m j)) with hN'def
  have hT : KdT Z Φ Rop m β = N' ∘L N := rfl
  have hN : ∀ f ∈ W, N f ∈ W := fun f hf => by
    rw [hNdef, KdN, ContinuousLinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => hInv _ (hmβ i).1 _ ((hRW i).2.1 f hf)
  have hN' : ∀ a ∈ W, N' a ∈ W := fun a ha => by
    rw [hN'def, ContinuousLinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => (hRW' j).2.1 _ (hInv _ (boundedMeasurable_star₂ (hmβ j).1) _ ha)
  have adjN : ∀ a ∈ W, ∀ f' ∈ W, inner ℂ (N' a) f' = inner ℂ a (N f') := fun a ha f' hf' => by
    rw [hN'def, hNdef, KdN, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (hRW' j).2.2 _ (hInv _ (boundedMeasurable_star₂ (hmβ j).1) _ ha) f' hf', hss j, phi_adj hC (hmβ j).1]
  refine hP hSp hSp2 k r Z hr Sg Φ Rop hC hInv (KdT Z Φ Rop m β) ?_ ?_ ?_ u hu
  · intro f hf
    rw [hT, ContinuousLinearMap.comp_apply]
    exact hN' _ (hN f hf)
  · intro f hf f' hf'
    rw [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjN _ (hN f hf) f' hf',
      ← inner_conj_symm f, adjN _ (hN f' hf') f hf, inner_conj_symm]
  · intro G hG
    rw [hT]
    show Commute (N' * N) (Φ G)
    refine Commute.mul_left ?_ ?_
    · rw [hN'def]
      refine Commute.sum_left _ _ _ fun j _ => ?_
      show Commute (Rop _ * Φ (star (m j))) (Φ G)
      exact Commute.mul_left (hC.2.2.1 _ G (hRW j).1 hG) (phi_comm hC (boundedMeasurable_star₂ (hmβ j).1) hG)
    · rw [hNdef, KdN]
      refine Commute.sum_left _ _ _ fun i _ => ?_
      show Commute (Φ (m i) * Rop (β i)) (Φ G)
      exact Commute.mul_left (phi_comm hC (hmβ i).1 hG) (hC.2.2.1 _ G (hmβ i).2 hG)

theorem weakEigenfunctionOfUnimodular_of (hI : CalculusPreservesSphericalClosure) (hJ : ExistsJointSpectralRepresentation) (hV : HaarPolynomialVolumeGrowth) (hF : FibrewiseWeakEigenfunction) : WeakEigenfunctionOfUnimodular := by
  intro hUni hSp hSat hGE hSp2 hKer hAp k _ _ _ r Z hr Sg n m β F hF0 hmβ Φ Rop hC w hw hN
  have hInv := hI hSp hSat hSp2 hKer hAp hUni k r Z hr Sg Φ Rop hC
  have hw' : hw.2.2.2.toLp w ∈ SphericalClosedSpan Z Sg :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  have hu := hInv _ (indicatorNeZero_boundedMeasurable F hF0) _ hw'
  obtain ⟨ν, U, hRp⟩ := hJ hSp hSat hSp2 hKer hAp hUni k r Z hr Sg n m β hmβ Φ Rop hC hInv _ hu
  exact hF hSp hSat hGE hSp2 hKer hAp hUni hV k r Z hr Sg n m β F hF0 hmβ Φ Rop hC hInv w hw ν U hRp hN

theorem j_of (hI : CalculusPreservesSphericalClosure) (hR : SmoothingAdjointOnSphericalClosure) (hP : SymmetricOperatorSpectralRep) : ArtinGalois.AutomorphicHeckeAnalysis.Kx.J := fun hF hV =>
  weakEigenfunctionOfUnimodular_of hI (existsJointSpectralRepresentation_of hR hP) hV hF

end ArtinGaloisProofs.SpectralDisintegrationKey
