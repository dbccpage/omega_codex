import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.EdgeVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.SlabPairingWeight
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

lemma slab_subset {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (D : Set X.Z) : X.slab D ⊆ D :=
  fun _ hz => hz.1

theorem omegaIntegralEqRayFormWedge_of_pieces (h1 : FubiniSimplexDomain) (h2 : RadialDecomposition) (h3 : RayFormRadialIntegral) (hTh : ArtinGalois.OmegaClosedThetaDecay.ThD) : ArtinGalois.RayForm.OmegaIntegralEqRayFormWedge := by
  unfold ArtinGalois.RayForm.OmegaIntegralEqRayFormWedge
  intro hT h1a h1b h2' hPS hQ hQL hStY hS1 K _ _ N X₀ b₀'
  have hH : Hyp := ⟨hT, h1a, h1b, h2', hPS, hQ, hQL, hStY, hS1⟩
  obtain ⟨ε, hε⟩ := h3 hTh hH K N X₀ b₀'
  refine ⟨ε, ?_⟩
  intro X b hfix hb D η om φ hD hη hφ hIs _ z' hz' β _ hβv
  have hsm : MeasurableSet (X.slab D) :=
    ArtinGaloisProofs.SlabStokes.measurableSet_slab₆ X hD.1
  have hεε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have hL : X.simplexChainIntegral om z' = z'.sum fun c' v' => kk X * ∫ z in X.slab D, rad X (SimplexIntegratedIntegrand X φ η c' v') z ∂X.μ := by
    unfold Setup.simplexChainIntegral
    refine Finsupp.sum_congr fun c' hc' => ?_
    have hcone : ∀ i, c'.2 i ∈ X.cone := hz'.1 c' hc'
    rw [← (h2 hTh hH K N X D φ η hD hη hφ c' hcone (z' c')).2, ← (h1 hTh hH K N X D φ η hD hη hφ c' hcone (z' c')).2]
    refine setIntegral_congr_fun (simp_compact X.q).measurableSet fun t ht => ?_
    rw [hIs _ (pt_mem X c'.2 hcone t ht)]
    rfl
  have hR : X.pair D β η = ∫ z in X.slab D, ((ε : ℤ) : ℂ) *
      (kk X * z'.sum fun c' v' => rad X (SimplexIntegratedIntegrand X φ η c' v') z) ∂X.μ := by
    unfold Setup.pair
    refine setIntegral_congr_fun hsm fun z hz => ?_
    have hzc : z.1 ∈ X.cone := hD.2.1 z (slab_subset X D hz)
    rw [top_eq X b φ η z' β hβv z hzc]
    unfold Finsupp.sum
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    exact hε X b hfix hb φ η hη hφ c' (hz'.1 c' (Finsupp.mem_support_iff.2 (Finsupp.mem_support_iff.1 hc'))) _ z hzc
  rw [hL, hR, integral_const_mul, integral_const_mul, ← mul_assoc, hεε, one_mul]
  unfold Finsupp.sum
  rw [integral_finsetSum _ fun c' hc' => (h2 hTh hH K N X D φ η hD hη hφ c' (hz'.1 c' hc') _).1,
    Finset.mul_sum]

end ArtinGaloisProofs.RayFormEdgeVectors
