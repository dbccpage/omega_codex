import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.Reduction
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.FundamentalChainIntegral
import Gln.ArtinConjecture.GaloisFields.NumberFields.CMTypes.Cardinality
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeBoundarySplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGalois.ConeIntegralRelativeDegree

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem card_pos : 0 < Fintype.card X.ι := by
  have h2 := ArtinGaloisProofs.CMTypeCardinality.two_mul_card_cmType X.Φ X.typ
  have hr : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨s, hs⟩ : X.Φ.Nonempty := Finset.card_pos.1 (by omega)
  exact Fintype.card_pos_iff.2 ⟨(⟨s, hs⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩

theorem integral_boundarySimplex_eq_zero (o : Fin (Fintype.card X.ι) ≃ X.ι) (hS : X.Std) {c : ℝ} {f : X.Z → ℂ}
    (hf : ∀ z, X.Short c z → f z = 0) (σ : Fin (Fintype.card X.ι) → X.Z) (hσ : ∀ i, (σ i).1 ∈ X.cone)
    (hσ2 : ∀ i j, (σ i).2 = (σ j).2) (hb : X.Bdc c (Finset.univ.image σ)) : SimplexConeIntegral X o f σ = 0 := by
  unfold SimplexConeIntegral
  rw [if_pos ⟨hσ, hσ2⟩]
  have hd : 0 < Fintype.card X.ι := card_pos X
  obtain ⟨a, ha, v, hv, hlat, hh⟩ := hb
  have htag : X.tag σ = QuotientGroup.mk a := by
    unfold Setup.tag
    rw [dif_pos hd]
    exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun y hy => ?_), mul_zero]
  have hyc : y ∈ X.cone := ArtinGaloisProofs.CupFundamentalIntegral.openSimplexCone_sub X hd σ hσ hy.1
  obtain ⟨t, ht, rfl⟩ := hy.1
  have hT : 0 < ∑ i, t i := Finset.sum_pos (fun i _ => ht i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hmem : Finset.univ.centerMass t (fun i => (σ i).1) ∈
      convexHull ℝ (((Finset.univ.image σ).image Prod.fst : Finset X.H) : Set X.H) :=
    Finset.centerMass_mem_convexHull _ (fun i _ => (ht i).le) hT (fun i _ => by simp)
  have h1 := hh _ hmem
  rw [Finset.centerMass, ArtinGaloisProofs.FineMeshShortVectors.scaleFreeLength_smul₂ X hyc _ (inv_pos.2 hT)] at h1
  have hs := ArtinGaloisProofs.CapProductCycle.short_of X hS hv hlat h1
  rw [htag, hf _ hs, zero_mul]

theorem intFun_of (h1 : IntInv) (h2 : ConeIntegralCocycle) : IntFun := by
  intro K _ _ N X o c hS hc f hfc hfi hfs
  refine ⟨SimplexConeIntegral X o f, h1 K N X o c f hS hc hfc hfi hfs, fun σ h h' => ?_, h2 K N X o c f hS hc hfc hfi hfs,
    fun σ h h' hb => integral_boundarySimplex_eq_zero X o hS hfs σ h h' hb⟩
  unfold SimplexConeIntegral
  rw [if_pos ⟨h, h'⟩]

theorem relativeBoundaryDecomposition_of_integralFunctional (h1 : IntInv) (h2 : ConeIntegralCocycle) (h3 : FundAll) (h4 : RelDeg) (h5 : IntDet) : ArtinGalois.RelativeBoundaryRefinement.RelativeBoundaryDecomposition :=
  join (intFun_of h1 h2) h3 h4 h5

end ArtinGaloisProofs.RelativeBoundarySplit
