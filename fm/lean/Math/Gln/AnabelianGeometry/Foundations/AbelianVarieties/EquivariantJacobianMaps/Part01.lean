import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ComposedMorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section R

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem sub_mem_prin_of_cl_eq {C' : Cv k Ω} {T' : ThetaVarietyData k Ω} {Φ' : C'.Frm} {d' : C'.Dv → Ω}
    {η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ} {i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)}
    (hJ' : C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i') (X Y : T'.M) (h : ZarhinThetaJacobians.cl T' X = ZarhinThetaJacobians.cl T' Y) :
    (i' X : C'.Dv) - (i' Y : C'.Dv) ∈ B.Prin Ω C'.F := by
  have h1 : X - Y ∈ T'.Λ := (QuotientAddGroup.eq_iff_sub_mem).1 h
  have := (hJ'.2.2.2.2.1 _).mp h1
  simpa [map_sub] using this

theorem divisorClass_eqv (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKth : Kth) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hSw0 : JacobianGaloisAuxiliaryD) (hKtd : Ktd)
    (hKtb : Ktb) (hneg : ThetaPullbackAlongNeg) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C C' : Cv k Ω}
    (hC : C.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModelWithThetaCharacteristic) {T : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i) (hT : T.IsThetaVariety p k C.g)
    {G G' : Type} [Group G] [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G') (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C) (hAu' : ∀ g, ρ' g ∈ RationalAutomorphisms k C')
    (ε : G → ℤ) {T' : ThetaVarietyData k Ω} {Φ' : C'.Frm} {d' : C'.Dv → Ω} {η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ}
    {i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)} (hJ' : C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i')
    (v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (hVq : IsEquivariantJacobianMap C C' T T' i i' ρ ρ' φ ε v) (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (n : ℤ)
    (hSq : IsTransposeCurveMap C C' T T' i' v π n) :
    ∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
      (i X₁ : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv) →
      π (B.HPlace.push (ka (ρ' (φ g))) V) - π (B.HPlace.push (ka (ρ' (φ g))) V') = ZarhinThetaJacobians.cl T X₁ := by
  intro g V V' X X₁ hX hX₁
  obtain ⟨hMor, -, -, hiff⟩ := hSq
  set γ := ρ g with hγdef
  set γ' := ρ' (φ g) with hγ'def
  have A1 := hInducedJacobianMapProperty p k k Ω hp hU C hC.1 hC T Φ d η i hJ hT γ (hAu g) (DegreeZeroDivisorPushHom i (ka γ))
    (DegreeZeroDivisorPushHom i (ka γ⁻¹)) (JacobianPushHom hJ (ka γ)) (JacobianPushHom hJ (ka γ⁻¹))
    (degreeZeroDivisorPushHom_spec i _) (degreeZeroDivisorPushHom_spec i _) (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)
  have hHom := A1.1.1
  have hMor2 := mor_jacobianPushHom_comp hAu0 hDe hp hU hC.1 hJ hT γ (hAu g) hHom hMor
  have hMor1 := mor_comp_place_push hAu0 hDe hp hU hC'.1 γ' (hAu' _) hMor
  have key := sub_const_of_common_pullbackClass hSw0 hKtd hneg hp hU hT hC'.1 hMor1 hMor2 ?_ V V'
  · have e : π (B.HPlace.push (ka γ') V) - π (B.HPlace.push (ka γ') V') =
        JacobianPushHom hJ (ka γ) (π V) - JacobianPushHom hJ (ka γ) (π V') := by
      have := key
      simp only [Function.comp_apply] at this
      rw [sub_eq_sub_iff_sub_eq_sub] at this
      exact this
    rw [e, ← map_sub, hX, jacobianPushHom_cl, ← degreeZeroDivisorPushHom_eq i (ka γ) X X₁ hX₁]
  · intro a _ _
    set a₀ := DegreeZeroDivisorPushHom i (ka γ⁻¹) a
    have ha : DegreeZeroDivisorPushHom i (ka γ) a₀ = a := gM_inv i γ a
    obtain ⟨Xa, hXa⟩ := QuotientAddGroup.mk_surjective (n • v (ZarhinThetaJacobians.cl T a))
    obtain ⟨X0, hX0⟩ := QuotientAddGroup.mk_surjective (n • v (ZarhinThetaJacobians.cl T a₀))
    have hKa : HasThetaPullbackDatum C' T π a (i' Xa : C'.Dv) := (hiff a Xa).mp hXa.symm
    have hK0 : HasThetaPullbackDatum C' T π a₀ (i' X0 : C'.Dv) := (hiff a₀ X0).mp hX0.symm
    have hK2 : HasThetaPullbackDatum C' T (JacobianPushHom hJ (ka γ) ∘ π) a (i' X0 : C'.Dv) := by
      have := A1.2.2 C' hC'.1 π a₀ _ hK0
      rwa [ha] at this
    have hK1 := kc_comp_push hKth hp hU hC'.1 γ' hT hMor a _ hKa
    refine ⟨_, hK1, ?_⟩
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (v (ZarhinThetaJacobians.cl T a₀))
    set Y₁ := DegreeZeroDivisorPushHom i' (ka γ') Y
    have hvY : v (ZarhinThetaJacobians.cl T a) = ZarhinThetaJacobians.cl T' Y₁ :=
      hVq.2.2.1 g a₀ a Y Y₁ (by rw [← ha, degreeZeroDivisorPushHom_spec]) (degreeZeroDivisorPushHom_spec i' _ Y) hY.symm
    have p1 : (i' Xa : C'.Dv) - (i' (n • Y₁) : C'.Dv) ∈ B.Prin Ω C'.F := by
      refine sub_mem_prin_of_cl_eq hJ' _ _ ?_
      show (QuotientAddGroup.mk Xa : ZarhinThetaJacobians.ThetaQuotientGroup T') = QuotientAddGroup.mk (n • Y₁)
      rw [hXa, hvY, QuotientAddGroup.mk_zsmul]
    have p0 : (i' X0 : C'.Dv) - (i' (n • Y) : C'.Dv) ∈ B.Prin Ω C'.F := by
      refine sub_mem_prin_of_cl_eq hJ' _ _ ?_
      show (QuotientAddGroup.mk X0 : ZarhinThetaJacobians.ThetaQuotientGroup T') = QuotientAddGroup.mk (n • Y)
      rw [hX0, ← hY, QuotientAddGroup.mk_zsmul]
    have p2 : B.HDiv.push (ka γ').inv (i' Xa : C'.Dv) - (i' (n • Y) : C'.Dv) ∈ B.Prin Ω C'.F := by
      have := B.push_mem_Prin (ka γ').inv p1
      have e2 : (i' (n • Y₁) : C'.Dv) = B.HDiv.push (ka γ') (i' (n • Y) : C'.Dv) := by
        rw [map_zsmul, map_zsmul, AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, map_zsmul,
          degreeZeroDivisorPushHom_spec]
      rw [e2, map_sub, DivisorPushAutomorphism.push_push_inv] at this
      exact this
    have hP : (i' X0 : C'.Dv) - B.HDiv.push (ka γ').inv (i' Xa : C'.Dv) ∈ B.Prin Ω C'.F := by
      have := sub_mem p0 p2
      rwa [sub_sub_sub_cancel_right] at this
    exact ((hKtb p k k Ω hp hU C' hC'.1 C.g T hT _ hMor2 a _ hK2).2 _).mpr hP

end R

end PadicSections.G.Mv
