import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.WeilPairingAlternating

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.WeilPairingAlternating

theorem adjointMaps_on_torsion (hAdE : AdE) (hS2 : ThetaVarieties.S2) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C C' : Cv K Ω) (hMd : C.IsCurveModelWithThetaCharacteristic) (hMd' : C'.IsCurveModelWithThetaCharacteristic)
    (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (hJd : C.IsJacobianData (k0 K k Ω) T₀ Φ d η i)
    (T₀' : ThetaVarietyData K Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T₀'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)) (hJd' : C'.IsJacobianData (k0 K k Ω) T₀' Φ' d' η' i')
    (hT₀ : T₀.IsThetaVariety p k C.g) (hT₀' : T₀'.IsThetaVariety p k C'.g)
    (AJ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀) (AJ' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀')
    (hAJ : ∀ V : C.CurvePlace₂, ∃ y : T₀.M, AJ V = ZarhinThetaJacobians.cl T₀ y ∧ (i y : C.Dv) = C.pnt V - C.pnt C.inf)
    (hAJ' : ∀ V : C'.CurvePlace₂, ∃ y : T₀'.M, AJ' V = ZarhinThetaJacobians.cl T₀' y ∧ (i' y : C'.Dv) = C'.pnt V - C'.pnt C'.inf)
    (u₁ : ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀') (v₁ : ZarhinThetaJacobians.ThetaQuotientGroup T₀' →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (v₂ : ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀') (e : ℕ)
    (hu₁ : u₁ ∈ ZarhinThetaJacobians.Hom k T₀ T₀') (hv₁ : v₁ ∈ ZarhinThetaJacobians.Hom k T₀' T₀)
    (hM1 : Mor k C T₀' (u₁ ∘ AJ)) (hM2 : Mor k C' T₀ ((p ^ e • v₁) ∘ AJ'))
    (hK1 : ∀ (a : T₀'.M) (X : T₀.M), v₁ (ZarhinThetaJacobians.cl T₀' a) = ZarhinThetaJacobians.cl T₀ X ↔ HasThetaPullbackDatum C T₀' (u₁ ∘ AJ) a (i X : C.Dv))
    (hK2 : ∀ (a : T₀.M) (X' : T₀'.M), v₂ (ZarhinThetaJacobians.cl T₀ a) = ZarhinThetaJacobians.cl T₀' X' ↔
      HasThetaPullbackDatum C' T₀ ((p ^ e • v₁) ∘ AJ') a (i' X' : C'.Dv)) :
    ∀ m : ℕ, ¬ p ∣ m → ∀ Q ∈ T₀.TorsionPreimageSubgroup m, v₂ (ZarhinThetaJacobians.cl T₀ Q) = (p ^ e • u₁) (ZarhinThetaJacobians.cl T₀ Q) := by
  intro m hm Q hQ
  have hpv : p ^ e • v₁ ∈ ZarhinThetaJacobians.Hom k T₀' T₀ :=
    nsmul_mem_hom (PadicSections.G.Stability₂.St_of_OK hT₀) hv₁ (p ^ e)
  have S := hS2 p K k Ω hp hU C.g T₀ hT₀ m hm
  have S' := hS2 p K k Ω hp hU C'.g T₀' hT₀' m hm
  obtain ⟨X', hX'⟩ := QuotientAddGroup.mk_surjective (v₂ (ZarhinThetaJacobians.cl T₀ Q))
  obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (u₁ (ZarhinThetaJacobians.cl T₀ Q))
  have hX'm : X' ∈ T₀'.TorsionPreimageSubgroup m := mem_torsion_of_map_class_eq m v₂ Q X' hQ hX'.symm
  have hYm : Y ∈ T₀'.TorsionPreimageSubgroup m := mem_torsion_of_map_class_eq m u₁ Q Y hQ hY.symm
  rw [← hX', AddMonoidHom.smul_apply, ← hY, ← QuotientAddGroup.mk_nsmul]
  apply QuotientAddGroup.eq.2
  have hnX := (T₀'.TorsionPreimageSubgroup m).neg_mem hX'm
  have hpY := (T₀'.TorsionPreimageSubgroup m).nsmul_mem hYm (p ^ e)
  refine S'.2.2.2.2.2.2.1 _ ((T₀'.TorsionPreimageSubgroup m).add_mem hnX hpY) ?_
  intro A' hA'
  obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (v₁ (ZarhinThetaJacobians.cl T₀' A'))
  have hZm : Z ∈ T₀.TorsionPreimageSubgroup m := mem_torsion_of_map_class_eq m v₁ A' Z hA' hZ.symm
  have e1 : T₀'.ee m Y A' * T₀.ee m Q Z = 1 :=
    hAdE p K k Ω hp hU C hMd.1 T₀ Φ d η i hJd hT₀ C'.g T₀' hT₀' u₁ hu₁ AJ hAJ hM1 m A' Z hm hA'
      ((hK1 A' Z).1 hZ.symm) Q Y hQ hY.symm
  have hZe : (p ^ e • v₁) (ZarhinThetaJacobians.cl T₀' A') = ZarhinThetaJacobians.cl T₀ (p ^ e • Z) := by
    rw [AddMonoidHom.smul_apply, ← hZ, ← QuotientAddGroup.mk_nsmul]
  have e2 : T₀.ee m (p ^ e • Z) Q * T₀'.ee m A' X' = 1 :=
    hAdE p K k Ω hp hU C' hMd'.1 T₀' Φ' d' η' i' hJd' hT₀' C.g T₀ hT₀ (p ^ e • v₁) hpv AJ' hAJ' hM2
      m Q X' hm hQ ((hK2 Q X').1 hX'.symm) A' (p ^ e • Z) hA' hZe
  have alt0 := weilPairing_mul_swap_eq_one₂ S.1 S.2.1 S.2.2.2.1 Z Q hZm hQ
  have alt' := weilPairing_mul_swap_eq_one₂ S'.1 S'.2.1 S'.2.2.2.1 X' A' hX'm hA'
  rw [weilPairing_nsmul_left₂ S.1 S.2.1 Z Q hZm hQ] at e2
  have ng := weilPairing_neg_left_mul S'.1 S'.2.1 X' A' hX'm hA'
  have hYa : T₀'.ee m Y A' = T₀.ee m Z Q := eq_of_mul_eq_one_of_mul_eq_one₃ e1 alt0
  have hb : T₀'.ee m X' A' = T₀.ee m Z Q ^ (p ^ e) := eq_of_mul_eq_one_of_mul_eq_one₃ alt' e2
  rw [(S'.1 (-X') (p ^ e • Y) A' hnX hpY hA').1, weilPairing_nsmul_left₂ S'.1 S'.2.1 Y A' hYm hA' (p ^ e), hYa,
    ← hb, ng]

end PadicSections.G.Mv
