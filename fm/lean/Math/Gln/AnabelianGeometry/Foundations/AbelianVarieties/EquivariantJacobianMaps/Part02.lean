import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.MorphismSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section T

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem quotientClass_sum {T : ThetaVarietyData k Ω} {ι : Type} (s : Finset ι) (f : ι → T.M) :
    ZarhinThetaJacobians.cl T (∑ g ∈ s, f g) = ∑ g ∈ s, ZarhinThetaJacobians.cl T (f g) :=
  map_sum (QuotientAddGroup.mk' T.Λ) f s

theorem mor_finset_sum {p h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {C : Cv k Ω} {ι : Type}
    (s : Finset ι) (ψ : ι → C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hψ : ∀ g, Mor k C T (ψ g)) :
    Mor k C T (fun V => ∑ g ∈ s, ψ g V) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact morphism_zero hT C
  | insert g s hg ih =>
    have e : (fun V => ∑ x ∈ insert g s, ψ x V) = ψ g + fun V => ∑ x ∈ s, ψ x V := by
      funext V; simp [Finset.sum_insert hg]
    rw [e]; exact MorphismAddition.mor_add hT (hψ g) ih

theorem equivariantJacobianMap_auxiliary (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hSw0 : JacobianGaloisAuxiliaryD) (hKtd : Ktd)
    (hKtb : Ktb) (hKtf : Ktf) (hneg : ThetaPullbackAlongNeg) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C C' : Cv k Ω}
    (hC : C.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModelWithThetaCharacteristic) {T : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i) (hT : T.IsThetaVariety p k C.g)
    {G G' : Type} [Group G] [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G') (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C)
    (ε : G → ℤ) (hε : ∀ g, ε g⁻¹ = ε g) {T' : ThetaVarietyData k Ω} {Φ' : C'.Frm} {d' : C'.Dv → Ω}
    {η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ}
    {i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)} (hJ' : C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i')
    (v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (hVq : IsEquivariantJacobianMap C C' T T' i i' ρ ρ' φ ε v) (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (n : ℤ)
    (hSq : IsTransposeCurveMap C C' T T' i' v π n) :
    ∀ (V V' : C'.CurvePlace₂) (X : T.M) (Xs : G → T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
      (∀ g, (i (Xs g) : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv)) →
      ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g) = Fintype.card G • ZarhinThetaJacobians.cl T X := by
  intro V V' X Xs hX hXs
  obtain ⟨hMor, -, -, hiff⟩ := hSq
  have A1 : ∀ g, _ := fun g => hInducedJacobianMapProperty p k k Ω hp hU C hC.1 hC T Φ d η i hJ hT (ρ g) (hAu g)
    (DegreeZeroDivisorPushHom i (ka (ρ g))) (DegreeZeroDivisorPushHom i (ka (ρ g)⁻¹)) (JacobianPushHom hJ (ka (ρ g)))
    (JacobianPushHom hJ (ka (ρ g)⁻¹)) (degreeZeroDivisorPushHom_spec i _) (degreeZeroDivisorPushHom_spec i _)
    (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)
  have hMorg : ∀ g, Mor k C' T (JacobianPushHom hJ (ka (ρ g)) ∘ π) := fun g =>
    mor_jacobianPushHom_comp hAu0 hDe hp hU hC.1 hJ hT (ρ g) (hAu g) (A1 g).1.1 hMor
  set ψ : G → C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T := fun g W => ε g • (JacobianPushHom hJ (ka (ρ g)) ∘ π) W with hψdef
  have hψ : ∀ g, Mor k C' T (ψ g) := fun g => IntegerMultipleMorphism.morphism_zsmul hT (ε g) (hMorg g)
  have hM2 : Mor k C' T (fun W => ((Fintype.card G : ℕ) : ℤ) • π W) := IntegerMultipleMorphism.morphism_zsmul hT _ hMor
  have hM1 := mor_finset_sum hT Finset.univ ψ hψ
  have key := sub_const_of_common_pullbackClass hSw0 hKtd hneg hp hU hT hC'.1 hM1 hM2 ?_ V V'
  · rw [sub_eq_sub_iff_sub_eq_sub] at key
    have e1 : (∑ g, ψ g V) - (∑ g, ψ g V') = ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g) := by
      rw [← Finset.sum_sub_distrib, quotientClass_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [hψdef, Function.comp_apply]
      rw [← smul_sub, ← map_sub, hX, jacobianPushHom_cl, ← degreeZeroDivisorPushHom_eq i _ X (Xs g) (hXs g)]
      exact (QuotientAddGroup.mk_zsmul _ _ _).symm
    rw [← e1, key, ← smul_sub, hX, natCast_zsmul]
  · intro a _ _
    set ag : G → T.M := fun g => DegreeZeroDivisorPushHom i (ka (ρ g)⁻¹) a with hag
    have hag1 : ∀ g, DegreeZeroDivisorPushHom i (ka (ρ g)) (ag g) = a := fun g => gM_inv i (ρ g) a
    choose Xg hXg using fun g => QuotientAddGroup.mk_surjective (n • v (ZarhinThetaJacobians.cl T (ag g)))
    obtain ⟨Xa, hXa⟩ := QuotientAddGroup.mk_surjective (n • v (ZarhinThetaJacobians.cl T a))
    have hKg : ∀ g, HasThetaPullbackDatum C' T (ψ g) a (ε g • (i' (Xg g) : C'.Dv)) := by
      intro g
      have h0 : HasThetaPullbackDatum C' T π (ag g) (i' (Xg g) : C'.Dv) := (hiff _ _).mp (hXg g).symm
      have h1 := (A1 g).2.2 C' hC'.1 π (ag g) _ h0
      rw [hag1 g] at h1
      exact pullbackClass_zsmul hKtf hp hU hC'.1 hT (hMorg g) h1 (ε g)
    have hK1 := (mor_sum_and_hasThetaPullbackDatum_sum hKtf hKtd hp hU hC'.1 hT Finset.univ ψ hψ a _ hKg).2
    have hKa : HasThetaPullbackDatum C' T π a (i' Xa : C'.Dv) := (hiff a Xa).mp hXa.symm
    have hK2 := pullbackClass_zsmul hKtf hp hU hC'.1 hT hMor hKa ((Fintype.card G : ℕ) : ℤ)
    refine ⟨_, hK1, ?_⟩
    have hsumv : v (ZarhinThetaJacobians.cl T (∑ g, ε g • ag g)) = Fintype.card G • v (ZarhinThetaJacobians.cl T a) := by
      have hre : (∑ g, ε g • ag g) = ∑ g, ε g • DegreeZeroDivisorPushHom i (ka (ρ g)) a :=
        Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by
          simp only [Equiv.inv_apply, hε, map_inv, hag])
      rw [hre]
      exact hVq.2.2.2 a _ (fun g => degreeZeroDivisorPushHom_spec i _ a)
    have hsv : (∑ g, ε g • (n • v (ZarhinThetaJacobians.cl T (ag g)))) = n • v (ZarhinThetaJacobians.cl T (∑ g, ε g • ag g)) := by
      rw [quotientClass_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show ZarhinThetaJacobians.cl T (ε g • ag g) = ε g • ZarhinThetaJacobians.cl T (ag g) from QuotientAddGroup.mk_zsmul _ _ _,
        map_zsmul, smul_comm]
    have hcl : ZarhinThetaJacobians.cl T' (∑ g, ε g • Xg g) = ZarhinThetaJacobians.cl T' (((Fintype.card G : ℕ) : ℤ) • Xa) := by
      calc ZarhinThetaJacobians.cl T' (∑ g, ε g • Xg g) = ∑ g, ε g • ZarhinThetaJacobians.cl T' (Xg g) := by
            rw [quotientClass_sum]
            exact Finset.sum_congr rfl fun g _ => QuotientAddGroup.mk_zsmul _ _ _
        _ = ∑ g, ε g • (n • v (ZarhinThetaJacobians.cl T (ag g))) := by
            exact Finset.sum_congr rfl fun g _ => by rw [← hXg g]
        _ = n • v (ZarhinThetaJacobians.cl T (∑ g, ε g • ag g)) := hsv
        _ = n • (Fintype.card G • v (ZarhinThetaJacobians.cl T a)) := by rw [hsumv]
        _ = Fintype.card G • (n • v (ZarhinThetaJacobians.cl T a)) := smul_comm _ _ _
        _ = Fintype.card G • ZarhinThetaJacobians.cl T' Xa := by rw [← hXa]
        _ = ZarhinThetaJacobians.cl T' (((Fintype.card G : ℕ) : ℤ) • Xa) := by
            rw [show ZarhinThetaJacobians.cl T' (((Fintype.card G : ℕ) : ℤ) • Xa) = ((Fintype.card G : ℕ) : ℤ) • ZarhinThetaJacobians.cl T' Xa from
              QuotientAddGroup.mk_zsmul _ _ _, natCast_zsmul]
    have hP := sub_mem_prin_of_cl_eq hJ' _ _ hcl
    have hP' : ((((Fintype.card G : ℕ) : ℤ) • (i' Xa : C'.Dv)) -
        (∑ g, ε g • (i' (Xg g) : C'.Dv))) ∈ B.Prin Ω C'.F := by
      have := neg_mem hP
      simpa [map_sum, map_zsmul] using this
    exact ((hKtb p k k Ω hp hU C' hC'.1 C.g T hT _ hM2 a _ hK2).2 _).mpr hP'

end T

end PadicSections.G.Mv
