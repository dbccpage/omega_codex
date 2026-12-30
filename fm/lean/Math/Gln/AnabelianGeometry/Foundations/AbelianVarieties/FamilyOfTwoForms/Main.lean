import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.ScalingStatement

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Z

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

private theorem IntegerMultipleMorphism.thetaFieldOfDefinition_zero {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) : T.fl 0 = ⊥ :=
  hT.o5c 0 T.Λ.zero_mem

private theorem IntegerMultipleMorphism.thetaFieldOfDefinition_neg_le {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X : T.M) :
    T.fl (-X) ≤ T.fl X := by
  have := hT.o5d 0 X
  rwa [zero_sub, IntegerMultipleMorphism.thetaFieldOfDefinition_zero hT, bot_sup_eq] at this

private theorem IntegerMultipleMorphism.thetaFieldOfDefinition_add_le {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X Y : T.M) :
    T.fl (X + Y) ≤ T.fl X ⊔ T.fl Y := by
  have := hT.o5d X (-Y)
  rw [sub_neg_eq_add] at this
  exact this.trans (sup_le_sup_left (IntegerMultipleMorphism.thetaFieldOfDefinition_neg_le hT Y) _)

private theorem IntegerMultipleMorphism.thetaFieldOfDefinition_nsmul_le {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X : T.M) :
    ∀ n : ℕ, T.fl (n • X) ≤ T.fl X
  | 0 => by rw [zero_smul, IntegerMultipleMorphism.thetaFieldOfDefinition_zero hT]; exact bot_le
  | n + 1 => by
    rw [succ_nsmul]
    exact (IntegerMultipleMorphism.thetaFieldOfDefinition_add_le hT _ _).trans (sup_le (IntegerMultipleMorphism.thetaFieldOfDefinition_nsmul_le hT X n) le_rfl)

private theorem IntegerMultipleMorphism.thetaFieldOfDefinition_zsmul_le {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X : T.M) (m : ℤ) :
    T.fl (m • X) ≤ T.fl X := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact IntegerMultipleMorphism.thetaFieldOfDefinition_nsmul_le hT X n
  | negSucc n =>
    rw [negSucc_zsmul]
    exact (IntegerMultipleMorphism.thetaFieldOfDefinition_neg_le hT _).trans (IntegerMultipleMorphism.thetaFieldOfDefinition_nsmul_le hT X _)

private theorem IntegerMultipleMorphism.fl_le_of_sub_mem_lattice₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (y z : T.M)
    (hz : y - z ∈ T.Λ) : T.fl y ≤ T.fl z := by
  have := IntegerMultipleMorphism.thetaFieldOfDefinition_add_le hT (y - z) z
  rwa [sub_add_cancel, hT.o5c _ hz, bot_sup_eq] at this

theorem IntegerMultipleMorphism.morphism_zsmul {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (m : ℤ) (hM : Mor k C T π) : Mor k C T (fun V => m • π V) := by
  intro V y hy
  obtain ⟨y0, hy0⟩ := QuotientAddGroup.mk_surjective (π V)
  obtain ⟨h1, h2, h3⟩ := hM V y0 hy0.symm
  have hy' : ZarhinThetaJacobians.cl T (m • y0) = ZarhinThetaJacobians.cl T y := by
    rw [← hy]; show ZarhinThetaJacobians.cl T (m • y0) = m • π V; rw [← hy0]; rfl
  have hrel : y - m • y0 ∈ T.Λ := by
    have := (QuotientAddGroup.eq_iff_sub_mem).1 hy'
    simpa using T.Λ.neg_mem this
  refine ⟨(IntegerMultipleMorphism.fl_le_of_sub_mem_lattice₂ hT y _ hrel).trans ((IntegerMultipleMorphism.thetaFieldOfDefinition_zsmul_le hT y0 m).trans h1), ?_, ?_⟩
  · intro σ hσ
    show m • π (C.gp σ V) = ZarhinThetaJacobians.cl T (σ • y)
    rw [h2 σ hσ]
    show ZarhinThetaJacobians.cl T (m • (σ • y0)) = ZarhinThetaJacobians.cl T (σ • y)
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    have e : m • (σ • y0) - σ • y = σ • (-(y - m • y0)) := by
      rw [neg_sub, smul_sub]
      congr 1
      exact (map_zsmul (DistribSMul.toAddMonoidHom T.M σ) m y0).symm
    rw [e]
    exact (hT.o4 σ).1 _ (T.Λ.neg_mem hrel)
  · intro s u rd rp hs hR
    show m • π (rp V) = ZarhinThetaJacobians.cl T (T.red s y)
    rw [h3 s u rd rp hs hR]
    show ZarhinThetaJacobians.cl T (m • T.red s y0) = ZarhinThetaJacobians.cl T (T.red s y)
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    have e : m • T.red s y0 - T.red s y = T.red s (-(y - m • y0)) := by
      rw [map_neg, map_sub, map_zsmul, neg_sub]
    rw [e]
    exact (hT.o8 s hs).1 _ (T.Λ.neg_mem hrel)

end Z

theorem IntegerMultipleMorphism.st5_of_ss_of_famU (hSS : CurveJacobianStatementD) (hF : IntegerMultipleMorphismFamily.ExistsScaledTwoFormFamily) : BicanonicalAuxiliaryD := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT h8 hCz C hC hNH Δ π hM hO hFi C' hC' hNH' Δ' π' hM' hO' hFi'
    ks ks' hk hk' hOr hPr ⟨hOn, hFnt⟩
  obtain ⟨m, hm, U, hFam, a, D, hG, hK, hNl, hSt⟩ :=
    hF p K k Ω hp hU h T hT h8 hCz C hC hNH Δ π hM hO hFi C' hC' hNH' Δ' π' hM' hO' hFi' ks ks' hk hk' hOr hPr
  have hOnm : SumMapGenericallyInjective C' C (k0 K k Ω) T (fun V => m • π' V) (fun V => m • π V) := by
    intro n hn P₁ V₁ P₂ V₂ hG2 he
    refine hOn (n * m) (mul_ne_zero hn hm) P₁ V₁ P₂ V₂ hG2 ?_
    simpa only [← smul_add, mul_smul] using he
  have hFm : HasFiniteMultipleSumFibres C' C T (fun V => m • π' V) (fun V => m • π V) := by
    intro n hn x
    have := hFnt (n * m) (mul_ne_zero hn hm) x
    simpa only [← smul_add, mul_smul] using this
  have hD := hSS p K k Ω hp hU h T hT h8 hCz C' C hC'.1 hC.1 Δ' Δ _ _
    (IntegerMultipleMorphism.morphism_zsmul hT m hM') (IntegerMultipleMorphism.morphism_zsmul hT m hM) U hOnm hFm hFam
  rcases hD a D hG hK with h1 | h1
  · exact hNl h1
  · exact hSt h1


end PadicSections.G.Mv
