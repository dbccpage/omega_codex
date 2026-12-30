import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.GenericToAll
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalLift

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GenericPartnerPoint

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem unif_not_const {C : Cv k Ω} {V : C.CurvePlace₂} {b : Ω} (h : B.IsUnif V (algebraMap Ω C.F b)) : False := by
  have h0 := B.Voc_unif_ne_zero V h
  have hb : b ≠ 0 := by rintro rfl; exact h0 (by simp)
  have h1 : algebraMap Ω C.F b ∈ V.1 := V.2.1 b
  have h2 : algebraMap Ω C.F b⁻¹ ∈ V.1 := V.2.1 b⁻¹
  have a1 := (ValuationSubring.valuation_le_one_iff V.1 _).2 h1
  have a2 := (ValuationSubring.valuation_le_one_iff V.1 _).2 h2
  have hm : V.1.valuation (algebraMap Ω C.F b) * V.1.valuation (algebraMap Ω C.F b⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb, map_one, map_one]
  have : V.1.valuation (algebraMap Ω C.F b) = 1 := by
    by_contra hne
    have hlt : V.1.valuation (algebraMap Ω C.F b) < 1 := lt_of_le_of_ne a1 hne
    have := mul_lt_one_of_lt_of_le hlt a2
    rw [hm] at this
    exact lt_irrefl _ this
  exact absurd h.1 (by rw [this]; exact lt_irrefl 1)

theorem t_ex (hGn : PlaceDivisorTowerClause) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    (V : C.CurvePlace₂) : ∃ t ∈ C.F₀, t ∉ Set.range (algebraMap Ω C.F) ∧ t ∈ V.1 := by
  obtain ⟨t, ht0, htV, hu⟩ := (hGn p k k Ω hp hU C hC).1 V
  refine ⟨t, ht0, ?_, htV⟩
  rintro ⟨a, rfl⟩
  rw [← map_sub] at hu
  exact unif_not_const hu

theorem not_rationalPoint_of_generic (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P) : ¬ C.IsRationalPointOver (k0 k k Ω) P := by
  intro hPt
  obtain ⟨t, ht0, htc, htP⟩ := t_ex hGn hp hU hC P
  have hv := (hPv p k k Ω hp hU C hC (k0 k k Ω) P).1 hPt t ht0 htP
  have htr := (RationalPointLift.gpT hp hU hC (k0 k k Ω) P ht0 htc htP).1 hP
  exact htr (isAlgebraic_algebraMap (⟨_, hv⟩ : k0 k k Ω))

theorem partner_gen (hC0 : C0) (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) (hPc : GaloisActionFirstClause) {p h : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (hI : I1 k C T π) {N : ℕ} (hN : N ≠ 0) {c : ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hc : ∀ V, ∃ V', N • (π V + π V') = c) {P V' : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P)
    (hPV : N • (π P + π V') = c) : C.IsGenericPointOver (k0 k k Ω) V' := by
  by_contra hng
  have hCl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (hC0 p k k Ω hp hU).1
  have hle := RationalPointLift.pointField_le_of_not_generic hp hU hC hCl le_rfl hng
  obtain ⟨y', hy', hFx'⟩ := RationalPointLift.lift hT hπ hCl hle
  obtain ⟨y₀, hy₀, hFx₀, -⟩ := GenericToAll.c_rep hC0 hp hU hT hπ hI hN hc
  obtain ⟨yP, hyP⟩ := QuotientAddGroup.mk_surjective (π P)
  obtain ⟨hI1, -⟩ := hI (N : ℤ) (by exact_mod_cast hN)
  have hfix : ∀ σ : Ω ≃ₐ[k] Ω, (∀ a ∈ k0 k k Ω, σ a = a) → C.gp σ P = P := by
    intro σ hσ
    have hm := (hπ P yP hyP.symm).2.1 σ hσ
    have hrel : N • yP - (y₀ - N • y') ∈ T.Λ := by
      apply (QuotientAddGroup.eq_iff_sub_mem).1
      change ZarhinThetaJacobians.cl T (N • yP) = ZarhinThetaJacobians.cl T (y₀ - N • y')
      have e1 : ZarhinThetaJacobians.cl T (N • yP) = N • π P := by
        rw [← hyP]; rfl
      have e2 : ZarhinThetaJacobians.cl T (y₀ - N • y') = c - N • π V' := by
        rw [hy', ← hy₀]; rfl
      rw [e1, e2, ← hPV, smul_add]; abel
    have hrel' := (hT.o4 σ).1 _ hrel
    have es : ∀ z : T.M, σ • (N • z) = N • (σ • z) := fun z =>
      map_nsmul (DistribSMul.toAddMonoidHom T.M σ) N z
    rw [smul_sub, smul_sub, hFx₀ σ hσ, es y', hFx' σ hσ] at hrel'
    apply hI1 P (C.gp σ P) hP
    symm
    rw [natCast_zsmul, natCast_zsmul, hm]
    have e3 : N • ZarhinThetaJacobians.cl T (σ • yP) = ZarhinThetaJacobians.cl T (σ • (N • yP)) := by
      rw [es]; rfl
    rw [e3, ← hyP]
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    have e4 : σ • (N • yP) - N • yP = (σ • (N • yP) - (y₀ - N • y')) - (N • yP - (y₀ - N • y')) := by
      abel
    show σ • (N • yP) - N • yP ∈ T.Λ
    rw [e4]
    exact T.Λ.sub_mem hrel' hrel
  have hPt := ((hPc p k k Ω hp hU C hC (k0 k k Ω) P hCl).1).1 hfix
  exact not_rationalPoint_of_generic hGn hPv hp hU hC hP hPt

theorem sigma_ex (hXt : PlaceDivisorEleventhStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    (hCl : IsAlgClosedFiniteTrdeg (k0 k k Ω)) {P V' : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P) (hV' : C.IsGenericPointOver (k0 k k Ω) V') :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ a ∈ k0 k k Ω, σ a = a) ∧ C.gp σ P = V' := by
  have hmap : (k0 k k Ω).map (AlgEquiv.refl : Ω ≃ₐ[k] Ω).toAlgHom = k0 k k Ω := by
    ext x; simp
  obtain ⟨σ, hσ, hσP⟩ := (hXt p k k Ω hp hU C hC (k0 k k Ω) P le_rfl hP).2 AlgEquiv.refl V' hCl.2
    (by rw [hmap]; exact hV')
  exact ⟨σ, fun a ha => by rw [hσ a ha]; rfl, hσP⟩

end GenericPartnerPoint

end PadicSections.G.Mv
