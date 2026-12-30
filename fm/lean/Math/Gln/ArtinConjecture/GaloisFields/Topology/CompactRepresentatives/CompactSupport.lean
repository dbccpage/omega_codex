import Gln.ArtinConjecture.GaloisFields.Topology.CompactRepresentatives.Reduction
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.CompactTruncation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CompactRepresentative
open ArtinGalois.CompactRepresentativeBorel
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinSoluble

theorem Phi_card_pos {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) : 0 < X.Φ.card := by
  have hc : 0 < Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := Fintype.card_pos_iff.1 hc
  rw [Finset.card_pos]
  by_cases h : σ ∈ X.Φ
  · exact ⟨σ, h⟩
  · refine ⟨(starRingEnd ℂ).comp σ, ?_⟩
    by_contra h'
    exact h ((X.typ σ).2 h')

theorem cptOfFar_holds : CptOfFar := by
  intro K _ _ N X n w c hStd hc hw hvan
  obtain ⟨C, A, hC, hCc, hcov⟩ := ArtinGalois.FundamentalChainSplit.truncCpt_holds K N X hStd c hc
  refine
    { smooth := hw.smooth
      eqv := hw.eqv
      lev := hw.lev
      scale := hw.scale
      basic := hw.basic
      closed := hw.closed
      cpt := ⟨C, A, hC, hCc, fun x hx a hne => ?_⟩ }
  have hM : 0 < X.m (x, QuotientGroup.mk a) := mul_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _)
  have hk : (0 : ℝ) < ((N * X.Φ.card : ℕ) : ℝ) := by
    have := Phi_card_pos X
    have := X.pos
    positivity
  set s : ℝ := X.m (x, QuotientGroup.mk a) ^ (-(1 : ℝ) / ((N * X.Φ.card : ℕ) : ℝ)) with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hM _
  have hsk : s ^ (N * X.Φ.card) * X.m (x, QuotientGroup.mk a) = 1 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, div_mul_cancel₀ _ hk.ne', Real.rpow_neg_one,
      inv_mul_cancel₀ hM.ne']
  have hsx : s • x ∈ X.cone := ArtinGaloisProofs.z6quo.smul_cone X hs hx
  have hm1 : X.m (s • x, QuotientGroup.mk a) = 1 := by
    rw [← hsk]
    simp only [Setup.m]
    rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, mul_assoc]
  have hnot : ¬ X.Short c (s • x, QuotientGroup.mk a) := by
    intro hsh
    apply hne
    have h0 := hvan a (s • x) hsx hsh
    ext v
    rw [← hw.scale s hs x hx a v, h0]
    rfl
  obtain ⟨g, x₀, hx₀, a₀, ha₀, heq⟩ := hcov (s • x, QuotientGroup.mk a) hsx (by rw [hm1])
    (by rw [hm1]; exact Real.one_le_exp (by norm_num)) hnot
  simp only [Setup.vertexAction₂, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  rw [MulAction.Quotient.smul_mk] at h2
  have hu : (iK K N g * a)⁻¹ * a₀ ∈ X.U := QuotientGroup.eq.1 h2
  refine ⟨g⁻¹, s⁻¹, inv_pos.2 hs, x₀, hx₀, a₀, ha₀, ((iK K N g * a)⁻¹ * a₀)⁻¹, X.U.inv_mem hu, ?_, ?_⟩
  · rw [← h1]
    have e1 : X.act g (s • x) = s • X.act g x := by
      rw [← ArtinGaloisProofs.z6quo.coneActionLinear_apply, ← ArtinGaloisProofs.z6quo.coneActionLinear_apply, map_smul]
    have e2 : X.act g⁻¹ (s • X.act g x) = s • x := by
      rw [← ArtinGaloisProofs.z6quo.coneActionLinear_apply, map_smul, ArtinGaloisProofs.z6quo.coneActionLinear_apply, ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel,
        ArtinGaloisProofs.z6quo.act_one]
    rw [e1, e2, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  · rw [map_inv]
    group

end ArtinGaloisProofs.CompactRepresentative
