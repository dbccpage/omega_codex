import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightGaloisAction
open ArtinGalois.Fam

section loc
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

def mkU (y : v.adicCompletion K) (hy : Valued.v y = 1) : (v.adicCompletionIntegers K)ˣ :=
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  ⟨⟨y, hy.le⟩, ⟨y⁻¹, show Valued.v y⁻¹ ≤ 1 by rw [map_inv₀, hy, inv_one]⟩,
    Subtype.ext (mul_inv_cancel₀ hy0), Subtype.ext (inv_mul_cancel₀ hy0)⟩

theorem val_unit (u : (v.adicCompletionIntegers K)ˣ) :
    Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
  refine le_antisymm u.val.2 ?_
  have h3 : Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) *
      Valued.v (((u⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, map_one]
  calc 1 = _ := h3.symm
    _ ≤ _ * 1 := mul_le_mul' le_rfl (u⁻¹).val.2
    _ = _ := mul_one _

def integerInverseOrZero (y : v.adicCompletionIntegers K) : v.adicCompletionIntegers K :=
  if h : Valued.v (y : v.adicCompletion K) = 1 then ((mkU v _ h)⁻¹ : (v.adicCompletionIntegers K)ˣ) else 0

theorem emb : IsEmbedding (Units.val : (v.adicCompletionIntegers K)ˣ → v.adicCompletionIntegers K) := by
  refine Units.isEmbedding_val_mk' (f := integerInverseOrZero v) ?_ ?_
  · intro y hy
    obtain ⟨u, rfl⟩ := hy
    have h1 := val_unit v u
    have hs : {z : v.adicCompletion K | Valued.v (z - ((u : v.adicCompletionIntegers K) : v.adicCompletion K)) < 1} ∈
        𝓝 ((u : v.adicCompletionIntegers K) : v.adicCompletion K) := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz => ?_⟩
      rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hz
      simpa using hz
    have hopen : {z : v.adicCompletionIntegers K | Valued.v (z : v.adicCompletion K) = 1} ∈
        𝓝 (u : v.adicCompletionIntegers K) := by
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hs) fun z hz => ?_
      have hz' : Valued.v ((z : v.adicCompletion K) - ((u : v.adicCompletionIntegers K) : v.adicCompletion K)) <
          Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) := by rw [h1]; exact hz
      show Valued.v (z : v.adicCompletion K) = 1
      rw [← h1]
      exact Valuation.map_eq_of_sub_lt _ hz'
    have h0 : ((u : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := fun h => by
      rw [h, map_zero] at h1; exact zero_ne_one h1
    refine ContinuousAt.continuousWithinAt ?_
    rw [IsInducing.subtypeVal.continuousAt_iff]
    have hg : ContinuousAt (fun z : v.adicCompletionIntegers K => ((z : v.adicCompletion K))⁻¹)
        (u : v.adicCompletionIntegers K) :=
      (continuousAt_inv₀ h0).comp continuous_subtype_val.continuousAt
    refine hg.congr (Filter.mem_of_superset hopen fun z hz => ?_)
    show (z : v.adicCompletion K)⁻¹ = ((integerInverseOrZero v z : v.adicCompletionIntegers K) : v.adicCompletion K)
    simp only [integerInverseOrZero, dif_pos (show Valued.v (z : v.adicCompletion K) = 1 from hz)]
    rfl
  · intro u
    have h1 := val_unit v u
    simp only [integerInverseOrZero, dif_pos h1]
    rw [show mkU v _ h1 = u from Units.ext (Subtype.ext rfl)]

theorem dense_glob : Dense {u : (v.adicCompletionIntegers K)ˣ |
    ∃ x : K, ((u : v.adicCompletionIntegers K) : v.adicCompletion K) = algebraMap K _ x} := by
  intro u
  rw [(emb v).isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
    IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  rw [mem_closure_iff_nhds]
  intro t ht
  have h1 := val_unit v u
  have hs : {z : v.adicCompletion K | Valued.v (z - ((u : v.adicCompletionIntegers K) : v.adicCompletion K)) < 1} ∈
      𝓝 ((u : v.adicCompletionIntegers K) : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    refine ⟨1, fun z hz => ?_⟩
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hz
    simpa using hz
  obtain ⟨x, hx1, hx2⟩ := (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) K v).mem_nhds (Filter.inter_mem ht hs)
  have hv : Valued.v (algebraMap K (v.adicCompletion K) x) = 1 := by
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt _ (by rw [h1]; exact hx2)
  refine ⟨algebraMap K _ x, hx1, ⟨(mkU v _ hv : v.adicCompletionIntegers K), ⟨mkU v _ hv, ⟨x, rfl⟩, rfl⟩, rfl⟩⟩
end loc

theorem pDense : ArtinGalois.Fam.WeightGaloisAction.PDense := by
  unfold ArtinGalois.Fam.WeightGaloisAction.PDense
  intro B D G _ _ _ φ ψ hφ hψ h
  have := ArtinGaloisProofs.F8R_S.finite_P D
  have : Fintype D.P := Fintype.ofFinite _
  have hloc : ∀ (v : D.P) (u : (v.1.adicCompletionIntegers D.F)ˣ),
      φ (QuotientGroup.mk (atv v u)) = ψ (QuotientGroup.mk (atv v u)) := by
    intro v
    have hc : Continuous fun u : (v.1.adicCompletionIntegers D.F)ˣ =>
        (QuotientGroup.mk (Pi.mulSingle v u) : WeightGroup D) :=
      continuous_quot_mk.comp (continuous_mulSingle (A := fun w : D.P => (w.1.adicCompletionIntegers D.F)ˣ) v)
    refine congrFun (Continuous.ext_on (dense_glob v.1) (hφ.comp hc) (hψ.comp hc) ?_)
    rintro u ⟨x, hx⟩
    exact h v x u hx
  refine MonoidHom.ext fun w => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
  have e : ∀ χ : WeightGroup D →* G, χ (QuotientGroup.mk y) = ∏ v, χ (QuotientGroup.mk (atv v (y v))) := by
    intro χ
    have := map_prod (χ.comp (QuotientGroup.mk' _)) (fun v => Pi.mulSingle v (y v)) Finset.univ
    rw [Finset.univ_prod_mulSingle] at this
    exact this
  rw [e, e]
  exact Finset.prod_congr rfl fun v _ => hloc v (y v)
end ArtinGaloisProofs.WeightGaloisAction
