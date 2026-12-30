import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePointWeights.WeightConditions
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsCMSubfield UnrIn IsTotallyComplexField sqrtF I1 I2 I3 I4 I5 I6 I7 I8)
open ArtinGaloisProofs.InducedHodgeTateWeightStep ArtinGaloisProofs.InducedRepresentationBreaks
noncomputable section
namespace ArtinGaloisProofs.VertexLabelsAndWeights

theorem inv_conj_mem_inertia_inv_smul {P : Ideal Zb} {g : AbsGaloisRat} (hg : g ∈ Ine P) (σ : AbsGaloisRat) : σ⁻¹ * g * σ ∈ Ine (σ⁻¹ • P) := by
  intro x
  change (σ⁻¹ * g * σ) • x - x ∈ σ⁻¹ • P
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, smul_smul, show σ * (σ⁻¹ * g * σ) = g * σ by group,
    ← smul_smul]
  exact hg (σ • x)

theorem two_holds : TwoAll := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 u hu
  by_contra H
  push Not at H
  have hs3 : d7.s3 ≤ d7.kk := le_sup_right.trans le_sup_right
  have hfix : ∀ σ ∈ Gal d2.kp, ∀ x ∈ d7.s3, σ x = x := fun σ hσ x hx => by
    obtain ⟨g, hg, e⟩ := d7.inert3 u hu σ hσ
    rw [← e x hx]
    exact gal_iff.1 (H g hg.1) x (hs3 hx)
  have le1 : d7.s3 ≤ d2.kp := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup d2.kp]
    intro x hx g
    obtain ⟨g, hg⟩ := g
    exact hfix g hg x hx
  have eq : d7.s3 = d2.kp := le_antisymm le1 d7.st3.1.1
  have h3 := d7.deg3
  rw [eq] at h3
  have pos : 0 < Module.finrank ℚ d2.kp := Module.finrank_pos
  have := d7.p_lt_n0
  have := (Fact.out : p.Prime).two_le
  nlinarith

theorem unr_holds : UnrAll := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 P hP hpP g hg σ x hx
  have hQ : Over p (σ⁻¹ • P) := by
    obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hP hpP
    have := over_inducedPrime (j.comp (σ : Qb →+* Qb))
    rwa [inducedPrime_comp, inducedPrime_eq hj] at this
  have h1 := inv_conj_mem_inertia_inv_smul hg σ
  have hk := ArtinGaloisProofs.RelativeIndexOrder.Ine_le_Gal_kk d7 hQ h1
  have hm := mem_gal_compositum_of_mem_decomposition d7 hQ (Ideal.inertia_le_stabilizer _ h1) hk
  have e := gal_iff.1 hm x hx
  calc g (σ x) = σ ((σ⁻¹ * g * σ) x) := by simp [AlgEquiv.mul_apply]
    _ = σ x := by rw [e]

theorem cm_holds : CompositumIsCMField := by
  intro p _ d1 d2 d3 d4 d5 d6 d7
  have hEkM : d2.E ≤ d7.frakKCompositumM := (le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans
    ((baseField_le_extensionField d7).trans (kk_le_kM_subfield d7))
  have q1 := prime_pos d2.prime.1
  have q2 := prime_pos d2.prime.2.1
  have l1 := prime_pos d2.prime.2.2.1
  have l2 := prime_pos d2.prime.2.2.2
  refine ⟨fun c hc => ⟨ArtinGalois.Data.sq (-(d2.q1 : ℚ)), hEkM (IntermediateField.mem_adjoin_simple_self ℚ _), ?_⟩,
    fun c hc x hx => ?_, fun c c' hc hc' x hx => ?_⟩
  · rw [cc_neg hc (by linarith)]
    intro h
    have h0 : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) = 0 := by
      have : (2 : Qb) * ArtinGalois.Data.sq (-(d2.q1 : ℚ)) = 0 := by linear_combination -h
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have := sq_sq (-(d2.q1 : ℚ))
    rw [h0, zero_pow two_ne_zero] at this
    have := (algebraMap ℚ Qb).injective (this.symm.trans (map_zero _).symm)
    linarith
  · rw [← InfiniteGalois.fixedField_fixingSubgroup d7.frakKCompositumM] at hx ⊢
    intro g
    obtain ⟨g, hg⟩ := g
    have h := hx ⟨c⁻¹ * g * c, complexConjugation_conj_mem_gal_compositum d7 hc hg⟩
    change (c⁻¹ * g * c) x = x at h
    change g (c x) = c x
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
    have := congrArg c h
    rwa [← AlgEquiv.mul_apply c c⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at this
  · have hci := cc_inv hc
    have hk : c⁻¹ * c' ∈ Gal d2.k := by
      have f1 : ∀ a : ℚ, a < 0 → c⁻¹ * c' ∈ Gal (sqrtF a) := fun a ha => mem_gal_sqrtField_iff₃.2 (by
        rw [AlgEquiv.mul_apply, cc_neg hc' ha, hci, map_neg, cc_neg hc ha, neg_neg])
      have f2 : ∀ a : ℚ, 0 < a → c⁻¹ * c' ∈ Gal (sqrtF a) := fun a ha => mem_gal_sqrtField_iff₃.2 (by
        rw [AlgEquiv.mul_apply, cc_pos hc' ha, hci, cc_pos hc ha])
      exact gal_sup.2 ⟨gal_sup.2 ⟨f1 _ (by linarith), f1 _ (by linarith)⟩, f2 _ (by positivity)⟩
    have hkk : c⁻¹ * c' ∈ Gal d7.kk := gal_sup.2 ⟨hk, mul_mem (inv_mem (mem_Gal_kkp_of_isCC d7 hc)) (mem_Gal_kkp_of_isCC d7 hc')⟩
    have hkM : c⁻¹ * c' ∈ Gal d7.frakKCompositumM :=
      gal_sup.2 ⟨hkk, mul_mem (inv_mem (cc_M d6 hc)) (cc_M d6 hc')⟩
    have h := gal_iff.1 hkM x hx
    rw [AlgEquiv.mul_apply] at h
    have := congrArg c h
    rwa [← AlgEquiv.mul_apply c c⁻¹, mul_inv_cancel, AlgEquiv.one_apply, eq_comm] at this

theorem of_cos (hC : CosAll) : ArtinGalois.BNodes13.SpreadWeightsExist := of_split cm_holds unr_holds hC two_holds

end ArtinGaloisProofs.VertexLabelsAndWeights
