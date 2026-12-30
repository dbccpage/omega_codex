import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.CoefficientRingFinite
import Gln.ArtinConjecture.GaloisFields.LocalFields.TeichmullerExpansion.Convergence
set_option autoImplicit false
open Filter Topology ArtinGalois.Fam
noncomputable section
open DworkFamily.St (Ql)
open ArtinGaloisProofs.F8R_O ArtinGaloisProofs.TeichmuellerExpansion

theorem ArtinGalois.IntegralGeneratorsFiniteness.coefficientExtensionFiniteSpan_holds : ArtinGalois.IntegralGeneratorsFiniteness.CoefficientExtensionFiniteSpan := by
  unfold ArtinGalois.IntegralGeneratorsFiniteness.CoefficientExtensionFiniteSpan
  classical
  intro B c c' _
  have := c'.fin
  obtain ⟨π0, h0⟩ := exists_good c'.Ep
  have h := Obr_good h0
  set π := algebraMap (Ql B.p) ℂ_[B.p] π0
  have hT : ∀ t, IsTeichmuellerElement B.p t → t ∈ Obr (Oof B c'.Ep) := fun t ht => isT_mem_Obr _ ht
  have hpR : (B.p : ℂ_[B.p]) ∈ Obr (Oof B c'.Ep) := natCast_mem _ _
  obtain ⟨e, u, hu, he⟩ := exists_e h hpR
  have hinj : ∀ i j : ℕ, π ^ i = π ^ j ↔ i = j := fun i j =>
    ⟨fun hij => pow_right_injective₀ h.pos h.lt_one.ne (by simpa [norm_pow] using congrArg norm hij),
      fun hij => hij ▸ rfl⟩
  refine ⟨(Finset.range e).image (π ^ ·), fun t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact pow_mem h.mem i
  obtain ⟨a, ha, ex⟩ := expand h hT e hu he hx
  refine ⟨fun t => ∑ i ∈ Finset.range e, if π ^ i = t then a i else 0, fun t => ?_, ?_⟩
  · refine Subring.sum_mem _ fun i _ => ?_
    split_ifs
    · exact (le_sup_right : ArtinSoluble.Z.WittSubring B.p ≤ ArtinGalois.ZZ.CoefficientSubring c ⊔ ArtinSoluble.Z.WittSubring B.p) (ha i)
    · exact zero_mem _
  · rw [Finset.sum_image (fun i _ j _ hij => (hinj i j).1 hij), ex]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hinj, Finset.sum_ite_eq', hi, if_true]
