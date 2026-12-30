import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.MorphismEquivariance
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ThetaDivisorEquivariance

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem push_one_divisor {C : Cv k Ω} (D : C.Dv) : B.HDiv.push (ka (1 : C.F ≃ₐ[Ω] C.F)) D = D := by
  have h : B.HPlace.push (ka (1 : C.F ≃ₐ[Ω] C.F)) = id := by
    funext V; apply Subtype.ext; ext x
    simp [B.HPlace.push, ka, ValuationSubring.mem_comap]
    rfl
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, h, Finsupp.mapDomain_id]

theorem inducedMap_one_apply {C₀ : Cv k Ω} {T₀ : ThetaVarietyData k Ω} (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)) {G : Type} [Group G]
    (ρ : G →* (C₀.F ≃ₐ[Ω] C₀.F)) (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hu : ∀ (x : G) (X X₁ : T₀.M), (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ x)) (i X : C₀.Dv) →
      u x (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₀ X₁) (z : ZarhinThetaJacobians.ThetaQuotientGroup T₀) : u 1 z = z := by
  obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact hu 1 X X (by rw [map_one, push_one_divisor])

theorem ka_inv_eq {C : Cv k Ω} (γ : C.F ≃ₐ[Ω] C.F) : (ka γ).inv = ka γ⁻¹ := by
  have := kAut_of_inv_inv γ⁻¹
  rwa [inv_inv] at this

theorem fR4_L34 (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hPv : PlaceDivisorSecondStatement) (hKth : Kth) (hKtd : Ktd) (hKtf : Ktf)
    (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hneg : ThetaPullbackAlongNeg) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C₀ C' : Cv k Ω} (hC₀ : C₀.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModel) {T₀ : ThetaVarietyData k Ω} {Φ : C₀.Frm} {d : C₀.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C₀.F) →+ Additive Ωˣ} {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)}
    (hJ : C₀.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (hT₀ : T₀.IsThetaVariety p k C₀.g) {T : ThetaVarietyData k Ω}
    {r : ℕ} {ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T} {pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀}
    (hPwK : PwK k T₀ T ι pr) {π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C' T π')
    {G : Type} [Group G] [Fintype G] (ρ : G →* (C₀.F ≃ₐ[Ω] C₀.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C₀) (hAu' : ∀ g, ρ' g ∈ RationalAutomorphisms k C') (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hu : ∀ (x : G) (X X₁ : T₀.M), (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ x)) (i X : C₀.Dv) →
      u x (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₀ X₁) (t : Fin (r + 1))
    (hpr : ∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T₀.M), pr t (π' V - π' V') = ZarhinThetaJacobians.cl T₀ X →
      (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ g)) (i X : C₀.Dv) →
      pr t (π' (B.HPlace.push (ka (ρ' g)) V) - π' (B.HPlace.push (ka (ρ' g)) V')) = ZarhinThetaJacobians.cl T₀ X₁)
    (ε : G → ℤ) (a : T₀.M) (D₀ : C'.Dv) (hK0 : HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V - π' C'.inf)) a D₀) :
    HasThetaPullbackDatum C' T₀ (fun V => ∑ x, ε x • u x (pr t (π' V - π' C'.inf))) a
                           (∑ x, ε x • B.HDiv.push (ka (ρ' x⁻¹)) D₀) ∧
      HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V - π' C'.inf)) (∑ x, ε x • DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)) a)
        (∑ x, ε x • B.HDiv.push (ka (ρ' x⁻¹)) D₀) := by
  obtain ⟨-, hMw, huJ, hMe⟩ := morphism_equivariance_of_jacobian_action (hh := 0) hAu0 hDe hInducedJacobianMapProperty hPv hp hU hC₀ hC' hJ hT₀ hPwK hM ρ ρ' hAu hAu' u hu t hpr
  have hw := morphism_equivariant_on_classes (hh := 0) hp hU hC₀ hC' hJ hT₀ hPwK hM ρ ρ' hAu hAu' u hu t hpr
  have hum := jacobian_action_mul i ρ u hu
  set w : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀ := fun V => pr t (π' V - π' C'.inf) with hwdef
  have hK1 : ∀ x, HasThetaPullbackDatum C' T₀ (fun V => w (B.HPlace.push (ka (ρ' x)) V)) a (B.HDiv.push (ka (ρ' x⁻¹)) D₀) := by
    intro x
    have := kc_comp_push hKth hp hU hC' (ρ' x) hT₀ hMw a D₀ hK0
    rwa [ka_inv_eq, ← map_inv] at this
  have hM1 : ∀ x, Mor k C' T₀ (fun V => w (B.HPlace.push (ka (ρ' x)) V)) := fun x =>
    mor_comp_place_push hAu0 hDe hp hU hC' (ρ' x) (hAu' x) hMw
  have hHom : ∀ x, JacobianPushHom hJ (ka (ρ x)) ∈ ZarhinThetaJacobians.Hom k T₀ T₀ := fun x =>
    (hInducedJacobianMapProperty p k k Ω hp hU C₀ hC₀.1 hC₀ T₀ Φ d η i hJ hT₀ (ρ x) (hAu x) (DegreeZeroDivisorPushHom i (ka (ρ x)))
      (DegreeZeroDivisorPushHom i (ka (ρ x)⁻¹)) (JacobianPushHom hJ (ka (ρ x))) (JacobianPushHom hJ (ka (ρ x)⁻¹))
      (degreeZeroDivisorPushHom_spec i _) (degreeZeroDivisorPushHom_spec i _) (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)).1.1
  have hMu : ∀ x, Mor k C' T₀ (fun V => u x (w V)) := fun x => by
    have := mor_jacobianPushHom_comp hAu0 hDe hp hU hC₀.1 hJ hT₀ (ρ x) (hAu x) (hHom x) hMw
    convert this using 1; funext V; simp [huJ x]
  refine ⟨?_, ?_⟩
  · have hS := hasThetaPullbackDatum_sum_smul_map hKtd hKtf hneg hp hU hC' hT₀ Finset.univ ε _ hM1 a _ hK1
    have hMS : Mor k C' T₀ (fun V => ∑ x ∈ Finset.univ, ε x • w (B.HPlace.push (ka (ρ' x)) V)) :=
      mor_finset_sum hT₀ Finset.univ _ (fun x => IntegerMultipleMorphism.morphism_zsmul hT₀ (ε x) (hM1 x))
    refine hasThetaPullbackDatum_of_sub_const hKtd hKtf hp hU hC' hT₀ hMS (hMe ε) ?_ a _ hS
    intro V V'
    rw [sub_eq_sub_iff_sub_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← smul_sub, ← smul_sub, hw x V V', map_sub]
  · have hKx : ∀ x, HasThetaPullbackDatum C' T₀ w (DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)) a) (B.HDiv.push (ka (ρ' x⁻¹)) D₀) := by
      intro x
      have h1 : HasThetaPullbackDatum C' T₀ (fun V => u x (w V)) a (B.HDiv.push (ka (ρ' x⁻¹)) D₀) := by
        refine hasThetaPullbackDatum_of_sub_const hKtd hKtf hp hU hC' hT₀ (hM1 x) (hMu x) ?_ a _ (hK1 x)
        intro V V'
        rw [sub_eq_sub_iff_sub_eq_sub, hw x V V', map_sub]
      have A1 := hInducedJacobianMapProperty p k k Ω hp hU C₀ hC₀.1 hC₀ T₀ Φ d η i hJ hT₀ (ρ x⁻¹) (hAu x⁻¹)
        (DegreeZeroDivisorPushHom i (ka (ρ x⁻¹))) (DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)⁻¹)) (JacobianPushHom hJ (ka (ρ x⁻¹)))
        (JacobianPushHom hJ (ka (ρ x⁻¹)⁻¹)) (degreeZeroDivisorPushHom_spec i _) (degreeZeroDivisorPushHom_spec i _)
        (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)
      have h2 := A1.2.2 C' hC' _ a _ h1
      convert h2 using 1
      funext V
      simp only [Function.comp_apply, ← huJ, ← hum, inv_mul_cancel, inducedMap_one_apply i ρ u hu]
    exact hasThetaPullbackDatum_sum_smul_point hKta hKtb hKtc hKtf hp hU hC' hT₀ hMw Finset.univ ε _ _ hKx

end A

end PadicSections.G.Mv
