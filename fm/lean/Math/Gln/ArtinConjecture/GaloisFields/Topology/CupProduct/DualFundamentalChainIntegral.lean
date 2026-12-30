import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.Nondegeneracy
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.FundamentalChainIntegral
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.ConeFormula
import Gln.ArtinConjecture.GaloisFields.Analysis.ConeRadialIntegration.Main
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.ConeHomotopyAnyDegree
open ArtinGalois.Z ArtinGalois.CupProductOnCone ArtinGalois.PoincarePairingNondegeneracy ArtinSoluble

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem card_eq (X : Setup K N) : X.q' + X.q + 1 = Fintype.card X.ι := by
  have h := Fintype.card_congr X.b₀
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h
  have h2 : Fintype.card X.ι = Fintype.card (X.Φ × Fin N × Fin N) := rfl
  omega

theorem fN_short1 (X : Setup K N) {η' : X.ValuedDifferentialForm X.q'} {β : X.ValuedDifferentialForm X.q} {c : ℝ}
    (hv : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η' x a = 0) (z : X.Z) (hz : X.Short c z) :
    CupFundamentalIntegral.fN X η' β z = 0 := by
  by_cases h : z.1 ∈ X.cone
  · have e : η' z.1 z.2.out = 0 := hv z.1 h z.2.out (by rw [QuotientGroup.out_eq']; exact hz)
    rw [CupFundamentalIntegral.fN, if_pos h, z6quo.G, Setup.top, e]
    simp
  · exact if_neg h

theorem cupFundD (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hD : X.IsStrictFundamentalDomain D) (hη : X.Closed true η')
    (hv : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η' x a = 0) (hF : X.IsFund o c ch)
    (β : X.ValuedDifferentialForm X.q) (hβ : X.Closed0 false β) :
    X.pair D η' β = ∑ σ ∈ ch.support, ((ch σ * X.orient o σ : ℤ) : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ determinantSlab X (X.tag σ).out, X.top y (η' y (X.tag σ).out) (β y (X.tag σ).out) := by
  have hb := CupFundamentalIntegral.eqv_of' X hη
  have he := CupFundamentalIntegral.eqv_of X hβ
  have h := hF.2.2 D hD (CupFundamentalIntegral.fN X η' β) (CupFundamentalIntegral.fN_cont X hb he) (CupFundamentalIntegral.fN_inv X hb he)
    (fN_short1 X hv)
  have r : ∫ z in X.slab D, CupFundamentalIntegral.fN X η' β z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ = X.pair D η' β := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun z hz => hz.1)
      (ae_restrict_mem (μ := X.μ) hD.1)] with z hz
    exact CupFundamentalIntegral.fN_div X η' β z (hD.2.1 z hz)
  rw [← r, ← h]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  congr 1
  refine integral_congr_ae ?_
  have sub : X.openSimplexCone σ ∩ ArtinGalois.CupProductOnCone.determinantSlab X (X.tag σ).out ⊆ X.cone := fun y hy =>
    CupFundamentalIntegral.openSimplexCone_sub X (CupFundamentalIntegral.card_pos X) σ (hF.1 σ hσ).1 hy.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (ae_restrict_mem (μ := volume) (z6quo.cone_meas X))] with y hy
  exact CupFundamentalIntegral.fN_div X η' β (y, X.tag σ) hy

end
end ArtinGaloisProofs.ConeHomotopyAnyDegree
