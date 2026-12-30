import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.DegreeBoundStatements

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.RootOfUnityConjugatesDegree

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.DegreeBoundStatements

theorem rootOfUnityConjugatesDegreeBound_of (hX : PlaceDivisorTenthStatement) : RootOfUnityConjugatesDegreeBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU t U r hs hU0 hr hσ
  have hint : IsIntegral K t := hs.isIntegral
  have : IsAlgClosed Ω := hU.2.2.1
  have hcard := card_algHom_adjoin_integral K (K := Ω) hint hs
    (IsAlgClosed.splits ((minpoly K t).map (algebraMap K Ω)))
  have hext : ∀ φ : K⟮t⟯ →ₐ[K] Ω, ∃ σ : Ω ≃ₐ[K] Ω, σ t = φ (AdjoinSimple.gen K t) := by
    intro φ
    have : Algebra.IsAlgebraic K K⟮t⟯ := isAlgebraic_adjoin_simple hint
    obtain ⟨σ, hσ'⟩ := hX p K k Ω hp hU K⟮t⟯
      (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos) φ
    exact ⟨σ, hσ' (AdjoinSimple.gen K t)⟩
  have : U.FiniteIndex := ⟨hU0⟩
  let Z := (Polynomial.nthRoots r (1 : Ω)).toFinset
  have key : ∀ φ : K⟮t⟯ →ₐ[K] Ω, ∃ x : ((Ω ≃ₐ[K] Ω) ⧸ U) × Z,
      φ (AdjoinSimple.gen K t) = x.1.out ((x.2 : Ω) * t) := by
    intro φ
    obtain ⟨σ, hσ'⟩ := hext φ
    obtain ⟨hh, hq⟩ := QuotientGroup.mk_out_eq_mul U σ
    obtain ⟨z, hz, hzt⟩ := hσ ((hh : Ω ≃ₐ[K] Ω)⁻¹) (U.inv_mem hh.2)
    refine ⟨⟨QuotientGroup.mk σ, ⟨z, ?_⟩⟩, ?_⟩
    · simp only [Z, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots (by omega)).2 hz
    · show _ = (QuotientGroup.mk σ : (Ω ≃ₐ[K] Ω) ⧸ U).out (z * t)
      rw [hq, ← hσ', ← hzt, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  choose g hg using key
  have hv : ∀ φ : K⟮t⟯ →ₐ[K] Ω,
      ((algHomAdjoinIntegralEquiv K hint φ : Ω)) = φ (AdjoinSimple.gen K t) := fun φ => by
    conv_rhs => rw [← (algHomAdjoinIntegralEquiv K hint).symm_apply_apply φ]
    rw [algHomAdjoinIntegralEquiv_symm_apply_gen]
  have ginj : Function.Injective g := by
    intro φ ψ h
    apply (algHomAdjoinIntegralEquiv K hint).injective
    apply Subtype.ext
    rw [hv, hv, hg, hg, h]
  have hle := Nat.card_le_card_of_injective g ginj
  rw [hcard] at hle
  calc _ ≤ Nat.card (((Ω ≃ₐ[K] Ω) ⧸ U) × Z) := hle
    _ = U.index * Nat.card Z := by rw [Nat.card_prod, Subgroup.index]
    _ ≤ U.index * r := by
      apply Nat.mul_le_mul_left
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots r 1)

end PadicSections.G.RootOfUnityConjugatesDegree
