import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.SemilinearRankBound

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaClassCount

theorem kc_add_principalDivisor (hKb : Ktb) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hMo : Mor k C T π) {a : T.M} {D E : C.Dv} (hK : HasThetaPullbackDatum C T π a D) {g : C.F} (hg : g ≠ 0)
    (hE : B.IsDivOf Ω C.F g E) : HasThetaPullbackDatum C T π a (D + E) := by
  refine ((hKb p K k Ω hp hU C hC h T hT π hMo a D hK).2 (D + E)).2 ?_
  rw [sub_add_cancel_left]
  exact (B.Prin Ω C.F).neg_mem ⟨g, hg, hE⟩

theorem cnt_of (hTE : ThetaBasisStatements.EpsilonFunctionEquivariance) (hKb : Ktb) (hTn2 : TensorDifferentialAuxiliaryA) : ThetaBasisCount.Cnt := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
    a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ x₀₁ x₀₂ R J n₀ A b₁ b₂ r₁ r₂ f hd a D hGa hK
  obtain ⟨ha₀, hk01, hk02, hβ1, hβ2, hx1, hx2, hB1, hB2, hV1, hV2, -⟩ := hd
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  obtain ⟨σ, hσ, hσa⟩ := (Classical.choose_spec ((hT.o6d _ hk a₀ ha₀).2 a)).2.2 hGa
  obtain ⟨e₁, c₁, hc1⟩ := hK.1
  obtain ⟨e₂, c₂, hc2⟩ := hK.2
  have hK0 : K2 T π₁ π₂ a₀ D₀ := ⟨⟨e₀₁, c₀₁, hk01⟩, ⟨e₀₂, c₀₂, hk02⟩⟩
  have n01 : e₀₁ β₁ ≠ 0 := GenericFixedTheta.e_ne hp hU hT hM1 ha₀ hk01 hβ1 hV1
  have n02 : e₀₂ β₂ ≠ 0 := GenericFixedTheta.e_ne hp hU hT hM2 ha₀ hk02 hβ2 hV2
  have n1 : e₁ β₁ ≠ 0 := GenericFixedTheta.e_ne hp hU hT hM1 hGa hc1 hβ1 hV1
  have n2 : e₂ β₂ ≠ 0 := GenericFixedTheta.e_ne hp hU hT hM2 hGa hc2 hβ2 hV2
  obtain ⟨E01, hE01⟩ := (PadicSections.V.CBaseT_base Ω C₁.F hM1.1).2.2.1 _ n01
  obtain ⟨E02, hE02⟩ := (PadicSections.V.CBaseT_base Ω C₂.F hM2.1).2.2.1 _ n02
  obtain ⟨E1, hE1⟩ := (PadicSections.V.CBaseT_base Ω C₁.F hM1.1).2.2.1 _ n1
  obtain ⟨E2, hE2⟩ := (PadicSections.V.CBaseT_base Ω C₂.F hM2.1).2.2.1 _ n2
  have hTE1 := (hTE p K k Ω hp hU C₁ hM1 h T hT π₁ hMo1 a₀ a D₀.1 D.1 e₀₁ e₁ c₀₁ c₁ σ ha₀ hσ hσa
    hk01 hc1 β₁ x₀₁ hβ1 hx1 hB1).2 E01 E1 hE01 hE1
  have hTE2 := (hTE p K k Ω hp hU C₂ hM2 h T hT π₂ hMo2 a₀ a D₀.2 D.2 e₀₂ e₂ c₀₂ c₂ σ ha₀ hσ hσa
    hk02 hc2 β₂ x₀₂ hβ2 hx2 hB2).2 E02 E2 hE02 hE2
  have hKX0 : K2 T π₁ π₂ a₀ (D₀.1 + E01, D₀.2 + E02) :=
    ⟨kc_add_principalDivisor hKb hp hU hM1 hT hMo1 hK0.1 n01 hE01, kc_add_principalDivisor hKb hp hU hM2 hT hMo2 hK0.2 n02 hE02⟩
  have hKX : K2 T π₁ π₂ a (D.1 + E1, D.2 + E2) :=
    ⟨kc_add_principalDivisor hKb hp hU hM1 hT hMo1 ⟨e₁, c₁, hc1⟩ n1 hE1, kc_add_principalDivisor hKb hp hU hM2 hT hMo2 ⟨e₂, c₂, hc2⟩ n2 hE2⟩
  have hfam0 := hG.1 a₀ D₀ ha₀ hK0
  have hfamX0 := hG.1 a₀ _ ha₀ hKX0
  have hfamX := hG.1 a _ hGa hKX
  have hfamD := hG.1 a D hGa ⟨⟨e₁, c₁, hc1⟩, ⟨e₂, c₂, hc2⟩⟩
  let Φ : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂ := (AddMonoidHom.mulLeft (e₁ β₁ ⊗ₜ[Ω] e₂ β₂)).comp
    ((TensorGaloisAction C₁ C₂ σ).comp (AddMonoidHom.mulLeft ((e₀₁ β₁)⁻¹ ⊗ₜ[Ω] (e₀₂ β₂)⁻¹)))
  have hmap : ∀ t ∈ U a₀ D₀, Φ t ∈ U a D := by
    intro t ht
    have h1 : ((e₀₁ β₁)⁻¹ ⊗ₜ[Ω] (e₀₂ β₂)⁻¹) * t ∈ U a₀ (D₀.1 + E01, D₀.2 + E02) := by
      have := hfam0.2.2.1 _ _ (-E01, -E02) (inv_ne_zero n01) (inv_ne_zero n02)
        (DivisorOfProductInverse.divOf_inv hE01) (DivisorOfProductInverse.divOf_inv hE02) t ht
      have e : D₀ - (-E01, -E02) = (D₀.1 + E01, D₀.2 + E02) := Prod.ext (by simp) (by simp)
      rwa [e] at this
    have h2 := hfamX0.2.2.2.1 σ hσ _ h1
    have e2 : (C₁.gs σ (D₀.1 + E01, D₀.2 + E02).1, C₂.gs σ (D₀.1 + E01, D₀.2 + E02).2) =
        (D.1 + E1, D.2 + E2) := Prod.ext hTE1 hTE2
    rw [e2] at h2
    have e3 : σ • a₀ = a + (σ • a₀ - a) := by abel
    rw [e3, hfamX.2.1 _ hσa] at h2
    have h3 := hfamX.2.2.1 _ _ (E1, E2) n1 n2 hE1 hE2 _ h2
    have e4 : (D.1 + E1, D.2 + E2) - (E1, E2) = D := Prod.ext (by simp) (by simp)
    rw [e4] at h3
    exact h3
  have hs : ∀ (ω : Ω) (t : TensorFunctionField C₁ C₂), Φ (ω • t) = σ.toRingEquiv ω • Φ t := by
    intro ω t
    simp only [Φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_smul_comm]
    rw [GaloisActionBiforms.sg2_semi hTn2 hp hU hM1 hM2 Δ₁ Δ₂ σ, mul_smul_comm]
    rfl
  have hi : ∀ t, Φ t = 0 → t = 0 := by
    intro t ht
    simp only [Φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft] at ht
    exact TensorMapInjectivity.mul_inj _ _ (inv_ne_zero n01) (inv_ne_zero n02) _
      (TensorMapInjectivity.sg2_inj hTn2 hp hU hM1 hM2 Δ₁ Δ₂ σ _ (TensorMapInjectivity.mul_inj _ _ n1 n2 _ ht))
  haveI : FiniteDimensional Ω (TensorDifferentials Δ₁ Δ₂ D₀) := biformSpaceFiniteDimensional_holds K Ω C₁ C₂ hM1 hM2 Δ₁ Δ₂ D₀
  haveI : FiniteDimensional Ω (TensorDifferentials Δ₁ Δ₂ D) := biformSpaceFiniteDimensional_holds K Ω C₁ C₂ hM1 hM2 Δ₁ Δ₂ D
  haveI : FiniteDimensional Ω (U a₀ D₀) := Submodule.finiteDimensional_of_le hfam0.1
  haveI : FiniteDimensional Ω (U a D) := Submodule.finiteDimensional_of_le hfamD.1
  exact SemilinearRankBound.rank_le σ.toRingEquiv Φ hs hi _ _ hmap

end ThetaClassCount

end PadicSections.G.Mv
