import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

variable {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {n : ℕ}

theorem nrLOne_fixRat (l : ℕ) (a : Fin n → Option (HE.Cl K)) (δ : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a)
    (ht : δ (HR.tM l a) = HR.tM l a) (hc : ∀ x : HE.Cl K, δ (HR.cM l a x) = HR.cM l a x)
    (r : RatFunc (HE.Cl K)) :
    δ (algebraMap (RatFunc (HE.Cl K)) (HR.MarkedLineTower l a) r) = algebraMap (RatFunc (HE.Cl K)) (HR.MarkedLineTower l a) r := by
  have hP : (δ.toRingHom.comp (algebraMap (RatFunc (HE.Cl K)) (HR.MarkedLineTower l a))).comp
      (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K))) =
      (algebraMap (RatFunc (HE.Cl K)) (HR.MarkedLineTower l a)).comp
      (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K))) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [RatFunc.algebraMap_C]
      exact hc x
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [RatFunc.algebraMap_X]
      exact ht
  have := IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (HE.Cl K))) hP
  exact congrArg (fun φ : RatFunc (HE.Cl K) →+* HR.MarkedLineTower l a => φ r) this

theorem nrLOne_rest (π : E →* HE.GK K) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a) (hs : Function.Surjective be)
    (h : ∀ (g : HE.GK K) (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a), HR.FixesLineCoordinate l a gh →
      (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) → ∃ e : E, π e = g ∧ NrLRelAt π l a be e) :
    NrLRest π l a be := by
  intro g gh hT hC
  obtain ⟨e, he, gh0, hT0, hC0, hR⟩ := h g gh hT hC
  set δ : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a := gh0.symm.trans gh with hδ
  have hδt : δ (HR.tM l a) = HR.tM l a := by
    have h1 : gh0.symm (HR.tM l a) = HR.tM l a := by
      rw [RingEquiv.symm_apply_eq]; exact hT0.symm
    simp only [hδ, RingEquiv.trans_apply, h1]
    exact hT
  have hδc : ∀ x : HE.Cl K, δ (HR.cM l a x) = HR.cM l a x := by
    intro x
    have h1 : gh0.symm (HR.cM l a x) = HR.cM l a (g.symm x) := by
      rw [RingEquiv.symm_apply_eq, hC0, he, AlgEquiv.apply_symm_apply]
    simp only [hδ, RingEquiv.trans_apply, h1, hC, AlgEquiv.apply_symm_apply]
  let δ' : HR.MarkedLineGaloisGroup l a := AlgEquiv.ofRingEquiv (f := δ) (nrLOne_fixRat l a δ hδt hδc)
  have hδ' : ∀ y, δ' y = gh (gh0.symm y) := fun y => rfl
  obtain ⟨f0, hf0⟩ := hs δ'
  have hf0k : π f0.1 = 1 := f0.2
  refine ⟨f0.1 * e, by rw [map_mul, hf0k, one_mul, he], ?_⟩
  intro f x
  have key : (⟨(f0.1 * e) * f.1 * (f0.1 * e)⁻¹,
      (MonoidHom.normal_ker π).conj_mem f.1 f.2 (f0.1 * e)⟩ : π.ker) =
      f0 * ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ * f0⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
  rw [key, map_mul, map_mul, map_inv, hf0]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hR f, hδ']
  have h2 : gh0.symm ((δ')⁻¹ x) = gh.symm x := by
    rw [RingEquiv.symm_apply_eq]
    apply (AlgEquiv.injective δ')
    show δ' ((δ')⁻¹ x) = δ' (gh0 (gh.symm x))
    rw [hδ' (gh0 (gh.symm x)), RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
    exact AlgEquiv.apply_symm_apply δ' x
  rw [h2, RingEquiv.symm_apply_apply]

end GenusZeroPrimeToP
end G
end PadicSections
