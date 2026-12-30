import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Defs
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.SpecializationOfProducts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisConjugation.ActionHomomorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_div_mem_valuationSubring₂ {Ω ι : Type} [Field Ω] [Fintype ι] (w : ValuationSubring Ω) (a : ι → Ω)
    (ha : ∃ i, a i ≠ 0) : ∃ j, a j ≠ 0 ∧ ∀ i, a i / a j ∈ w := by
  obtain ⟨i₀, hi₀⟩ := ha
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => w.valuation (a i))
    ⟨i₀, Finset.mem_univ _⟩
  have hj0 : a j ≠ 0 := by
    intro h0
    have := hj i₀ (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hi₀ ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  refine ⟨j, hj0, fun i => ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  have hv : 0 < w.valuation (a j) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hj0
  exact (div_le_one₀ hv).2 (hj i (Finset.mem_univ _))

theorem specialization_value_eq {Ω : Type} [Field Ω] (s : Sp Ω) {a b b' : Ω} (h : s.SpecializesTo₂ a b)
    (h' : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  rfl

theorem rs_of_thetaSectionsSeparateJacobian (hsep : ThetaSectionsSeparateJacobian) (hk1 : SectionRatiosReduce) (hst : ThetaRatiosStableUpToConstant) (hDv : Dv)
    (hC0 : C0) : JacobianGaloisActionStatementA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT σ s s' hs hss X
  obtain ⟨m, hm, hpm⟩ : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
    by_cases h2 : p ∣ 2
    · refine ⟨3, by simp, fun h3 => ?_⟩
      exact hp.one_lt.ne' (Nat.dvd_one.mp (by simpa using Nat.dvd_sub h3 h2))
    · exact ⟨2, by simp, h2⟩
  have hm2 : 2 ≤ m := by simp at hm; omega
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  obtain ⟨-, hfin, hflm⟩ := hDv p K k Ω hp hU h T hT m hpm
  have hrep : ∀ x : T.TorsionQuotient m, ∃ cx : T.M, cx ∈ T.TorsionPreimageSubgroup m ∧ T.IsFixedOverSubfield (k0 K k Ω) cx ∧
      ∀ A (hA : A ∈ T.TorsionPreimageSubgroup m), (QuotientAddGroup.mk (⟨A, hA⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x → A - cx ∈ T.Λ := by
    intro x
    obtain ⟨y, hy, hfx⟩ := hT.o6b (k0 K k Ω) hk0 (Quotient.out x : T.TorsionPreimageSubgroup m)
      (hflm _ (Quotient.out x).2)
    have hyT : y ∈ T.TorsionPreimageSubgroup m := T.Λ.nsmul_mem hy m
    refine ⟨(Quotient.out x : T.TorsionPreimageSubgroup m) + y, (T.TorsionPreimageSubgroup m).add_mem (Quotient.out x).2 hyT, hfx, ?_⟩
    intro A hA hAx
    have e : (QuotientAddGroup.mk (Quotient.out x) : T.TorsionQuotient m) = QuotientAddGroup.mk ⟨A, hA⟩ :=
      (Quotient.out_eq x).trans hAx.symm
    have e2 := (QuotientAddGroup.eq.1 e)
    rw [AddSubgroup.mem_addSubgroupOf] at e2
    have e3 : A - ((Quotient.out x : T.TorsionPreimageSubgroup m) + y : T.M) =
        ((-(Quotient.out x) + (⟨A, hA⟩ : T.TorsionPreimageSubgroup m) : T.TorsionPreimageSubgroup m) : T.M) - y := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
    rw [e3]
    exact T.Λ.sub_mem e2 hy
  choose c hcT hcF hcE using hrep
  letI : Fintype (T.TorsionQuotient m) := @Fintype.ofFinite _ hfin
  have hcov : IsTorsionCoveringFamily k T m c :=
    ⟨fun x => ⟨hcT x, hcF x⟩, fun A hA => ⟨_, hcE _ A hA rfl⟩⟩
  have hσT : ∀ τ : Ω ≃ₐ[K] Ω, ∀ A ∈ T.TorsionPreimageSubgroup m, τ • A ∈ T.TorsionPreimageSubgroup m := by
    intro τ A hA
    show m • (τ • A) ∈ T.Λ
    have e := map_nsmul (DistribSMul.toAddMonoidHom T.M τ) m A
    simp only [DistribSMul.toAddMonoidHom_apply] at e
    rw [← e]
    exact (hT.o4 τ).1 _ hA
  have hcovσ : IsTorsionCoveringFamily k T m (fun x => σ • c x) := by
    refine ⟨fun x => ⟨hσT σ _ (hcT x), fun τ hτ => ?_⟩, fun A hA => ?_⟩
    · have hτ' : ∀ a ∈ k0 K k Ω, (σ⁻¹ * τ * σ) a = a := by
        intro a ha
        simp only [AlgEquiv.mul_apply]
        rw [hτ _ (algEquiv_apply_mem_baseField hU σ ha), ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
      have := hcF x (σ⁻¹ * τ * σ) hτ'
      calc τ • σ • c x = σ • ((σ⁻¹ * τ * σ) • c x) := by rw [← mul_smul, ← mul_smul]; group
        _ = σ • c x := by rw [this]
    · obtain ⟨x, hx⟩ := hcov.2 (σ⁻¹ • A) (hσT σ⁻¹ A hA)
      refine ⟨x, ?_⟩
      have := (hT.o4 σ).1 _ hx
      simpa [smul_sub] using this
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun τ _ => smul_zero τ
  have hn2 : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow two_ne_zero m)
  obtain ⟨hsec, hnz, -⟩ := hsep p K k Ω hp hU h T hT m hm hpm (T.TorsionQuotient m) c hcov
  obtain ⟨hsec', hnz', hsep'⟩ := hsep p K k Ω hp hU h T hT m hm hpm (T.TorsionQuotient m) _ hcovσ
  obtain ⟨j, hjX, hjw⟩ := exists_div_mem_valuationSubring₂ s.w (fun x => NormalizedThetaTranslate T m (c x) X) (hnz X)
  obtain ⟨hjZ, hToZ⟩ := hk1 p K k Ω hp hU h T hT (m ^ 2) 0 (T.TorsionQuotient m) _ hn2 hFx0 hsec hnz s X j hs
    hjX hjw
  obtain ⟨κ, hκ, hst'⟩ := hst p K k Ω hp hU h T hT m hm hpm (T.TorsionQuotient m) c hcov σ j
  have hs'k : s'.IsSpecializationOver (k0 K k Ω) := by
    intro a ha
    have := (hss (σ⁻¹ a) (σ⁻¹ a)).2 (hs _ (algEquiv_apply_mem_baseField hU σ⁻¹ ha))
    have e : σ (σ⁻¹ a) = a := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    rwa [e] at this
  obtain ⟨hσX, hrX⟩ := hst' X hjX
  obtain ⟨hσZ, hrZ⟩ := hst' (T.red s X) hjZ
  have hw' : ∀ i, NormalizedThetaTranslate T m (σ • c i) (σ • X) / NormalizedThetaTranslate T m (σ • c j) (σ • X) ∈ s'.w := by
    intro i
    rw [hrX i]
    refine mul_mem (hs'k _ (hκ i)).1 ?_
    have hmem := hjw i
    exact ((hss _ _).2 ⟨hmem, rfl⟩).1
  obtain ⟨hjR, hToR⟩ := hk1 p K k Ω hp hU h T hT (m ^ 2) 0 (T.TorsionQuotient m) _ hn2 hFx0 hsec' hnz' s'
    (σ • X) j hs'k hσX hw'
  have hagree : ∀ i, NormalizedThetaTranslate T m (σ • c i) (T.red s' (σ • X)) /
      NormalizedThetaTranslate T m (σ • c j) (T.red s' (σ • X)) =
      NormalizedThetaTranslate T m (σ • c i) (σ • T.red s X) / NormalizedThetaTranslate T m (σ • c j) (σ • T.red s X) := by
    intro i
    have h2 : s'.SpecializesTo₂ (NormalizedThetaTranslate T m (σ • c i) (σ • X) / NormalizedThetaTranslate T m (σ • c j) (σ • X))
        (NormalizedThetaTranslate T m (σ • c i) (σ • T.red s X) /
          NormalizedThetaTranslate T m (σ • c j) (σ • T.red s X)) := by
      rw [hrX i, hrZ i]
      exact PadicSections.G.FixedIntegerCombinations.to_mul s' (hs'k _ (hκ i)) ((hss _ _).2 (hToZ i))
    exact specialization_value_eq s' (hToR i) h2
  refine hsep' (σ • T.red s X) (T.red s' (σ • X))
    (NormalizedThetaTranslate T m (σ • c j) (T.red s' (σ • X)) / NormalizedThetaTranslate T m (σ • c j) (σ • T.red s X))
    (fun i => ?_)
  have e := hagree i
  rw [div_eq_div_iff hjR hσZ] at e
  field_simp
  linear_combination e

end PadicSections.G.Mv
