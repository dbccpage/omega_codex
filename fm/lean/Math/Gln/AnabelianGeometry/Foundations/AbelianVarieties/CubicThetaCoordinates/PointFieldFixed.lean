import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.FixedField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curvePair_pointField_le_automorphismFixedField (hIp : TensorSubspaceFirstProperty) (hS0a : S0a) (hS0b : S0b) (hC0 : C0) {p : ℕ} {K k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (hS : S.IsAdmissible₂ k p) (hO : SumMapGenericallyInjective C₁ C₂ (k0 K k Ω) T S.π₁ S.π₂) (x : S.X)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ r ∈ S.Rx (k0 K k Ω) x, σ r = r) :
    S.E (k0 K k Ω) x ≤ AutomorphismFixedField₂ σ := by
  have hk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc =>
    hσ c ((S.Rx (k0 K k Ω) x).algebraMap_mem ⟨c, hc⟩)
  have hb := hS.2.2.2.2.2.2.1
  have hne := hS.2.2.2.2.2.2.2 x
  set X := S.rep x with hXdef
  have hbσ : σ • S.b₀ = S.b₀ := hb σ hk
  have hne' : T.ϑ (σ • X + S.b₀) ≠ 0 := by
    obtain ⟨Q, -, hQ⟩ := (hT.o4 σ).2.2
    rw [← hbσ, ← smul_add, hQ]
    exact mul_ne_zero (Units.ne_zero _) ((map_ne_zero σ).mpr hne)
  have hsepX : σ • X - X ∈ T.Λ := by
    apply sub_mem_lattice_of_cubicTheta_proportional hIp hS0a hC0 hp hU hT hb
      (a := T.ϑ (σ • X + S.b₀) ^ 3 / T.ϑ (X + S.b₀) ^ 3)
      (div_ne_zero (pow_ne_zero 3 hne') (pow_ne_zero 3 hne))
    intro B hB hs
    have hg := (cubicThetaProduct_ratios_regular hS0a hS0b hC0 hp hU hT hb B hB hs).1
    have e1 := (hg.1 X (pow_ne_zero 3 hne)).2.2 σ hk
    have e2 := hσ _ (theta_quotient_mem_coordinateRing S x B hB hs)
    have heq : T.ThetaTranslateProduct B (σ • X) / T.ϑ (σ • X + S.b₀) ^ 3 = T.ThetaTranslateProduct B X / T.ϑ (X + S.b₀) ^ 3 :=
      e1.trans e2
    have n1 := pow_ne_zero 3 hne
    have n0 := pow_ne_zero 3 hne'
    field_simp at heq ⊢
    linear_combination heq
  have hfl : T.fl X ≤ AutomorphismFixedField₂ σ := fun a ha => hT.o5f X σ hsepX a ha
  have hM1 := hS.2.2.1
  have hM2 := hS.2.2.2.1
  have hG2 := hS.2.2.2.2.2.1
  set y₁ := Quotient.out (S.π₁ S.P₁) with hy₁
  set y₂ := Quotient.out (S.π₂ S.P₂) with hy₂
  have h₁ : S.π₁ S.P₁ = ZarhinThetaJacobians.cl T y₁ := (QuotientAddGroup.out_eq' _).symm
  have h₂ : S.π₂ S.P₂ = ZarhinThetaJacobians.cl T y₂ := (QuotientAddGroup.out_eq' _).symm
  have e1 := (hM1 S.P₁ y₁ h₁).2.1 σ hk
  have e2 := (hM2 S.P₂ y₂ h₂).2.1 σ hk
  have hx : ZarhinThetaJacobians.cl T X = x.1 := QuotientAddGroup.out_eq' _
  have hmx : S.m • x.1 = S.π₁ S.P₁ + S.π₂ S.P₂ := x.2
  have hD : y₁ + y₂ - S.m • X ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T (S.m • X) := by
      show (QuotientAddGroup.mk (y₁ + y₂) : ZarhinThetaJacobians.ThetaQuotientGroup T) = QuotientAddGroup.mk (S.m • X)
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul]
      change ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ = S.m • ZarhinThetaJacobians.cl T X
      rw [← h₁, ← h₂, hx, hmx]
    exact (QuotientAddGroup.eq_iff_sub_mem).mp this
  have hsm : σ • (S.m • X) = S.m • (σ • X) := by
    have := (DistribSMul.toAddMonoidHom T.M σ).map_nsmul S.m X
    simpa using this
  have hcl : ZarhinThetaJacobians.cl T (σ • y₁) + ZarhinThetaJacobians.cl T (σ • y₂) = ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ := by
    show (QuotientAddGroup.mk (σ • y₁) : ZarhinThetaJacobians.ThetaQuotientGroup T) + QuotientAddGroup.mk (σ • y₂) =
      QuotientAddGroup.mk y₁ + QuotientAddGroup.mk y₂
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem]
    have hσD := (hT.o4 σ).1 _ hD
    have hmD : S.m • (σ • X - X) ∈ T.Λ := AddSubgroup.nsmul_mem _ hsepX _
    have e : σ • y₁ + σ • y₂ - (y₁ + y₂) =
        σ • (y₁ + y₂ - S.m • X) - (y₁ + y₂ - S.m • X) + S.m • (σ • X - X) := by
      rw [smul_sub, smul_add, hsm, nsmul_sub]; abel
    rw [e]
    exact add_mem (sub_mem hσD hD) hmD
  have hon := hO 1 one_ne_zero S.P₁ (C₁.gp σ S.P₁) S.P₂ (C₂.gp σ S.P₂) hG2 (by
    rw [one_smul, one_smul, e1, e2, hcl, h₁, h₂])
  have hp1 := pointField_le_fixedField C₁ hS.1 σ (k0 K k Ω) hk S.P₁ hon.1
  have hp2 := pointField_le_fixedField C₂ hS.2.1 σ (k0 K k Ω) hk S.P₂ hon.2
  exact sup_le (sup_le hp1 hp2) hfl

end PadicSections.G.Mv
