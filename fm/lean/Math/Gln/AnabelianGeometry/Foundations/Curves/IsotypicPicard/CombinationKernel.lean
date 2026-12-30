import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.TrivialThetaDivisorSum

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem fR4_z2k (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hPv : PlaceDivisorSecondStatement) (hKth : Kth) (hKtd : Ktd) (hKtf : Ktf)
    (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hneg : ThetaPullbackAlongNeg) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C₀ C' : Cv k Ω} (hC₀ : C₀.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModel) {T₀ : ThetaVarietyData k Ω} {Φ : C₀.Frm} {d : C₀.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C₀.F) →+ Additive Ωˣ} {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)}
    (hJ : C₀.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (hT₀ : T₀.IsThetaVariety p k C₀.g) {T : ThetaVarietyData k Ω}
    {r : ℕ} {ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T} {pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀}
    (hPwK : PwK k T₀ T ι pr) {π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C' T π')
    {G : Type} [Group G] [Fintype G] (ρ : G →* (C₀.F ≃ₐ[Ω] C₀.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C₀) (hAu' : ∀ g, ρ' g ∈ RationalAutomorphisms k C') (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hu : ∀ (x : G) (X X₁ : T₀.M), (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ x)) (i X : C₀.Dv) →
      u x (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₀ X₁)
    (hpr : ∀ (t : Fin (r + 1)) (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T₀.M), pr t (π' V - π' V') = ZarhinThetaJacobians.cl T₀ X →
      (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ g)) (i X : C₀.Dv) →
      pr t (π' (B.HPlace.push (ka (ρ' g)) V) - π' (B.HPlace.push (ka (ρ' g)) V')) = ZarhinThetaJacobians.cl T₀ X₁)
    (ε : G → ℤ) (h0 : ∀ (t : Fin (r + 1)) (V : C'.CurvePlace₂), ∑ x, ε x • u x (pr t (π' V - π' C'.inf)) = 0)
    {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (c : Fin (r + 1) → ℤ_[l])
    (Mt : G → Matrix n n ℤ_[l])
    (hMt : ∀ x w, u x (ι₀ w) = ι₀ (Matrix.mulVec ((Mt x).map (fun z : ℤ_[l] => (z : ℚ_[l]))) w))
    (v : n → ℚ_[l]) :
    ∃ A : T.M, ZarhinThetaJacobians.cl T A = cv ι ι₀ c
        (∑ x, (ε x : ℚ_[l]) • Matrix.mulVec ((Mt x⁻¹).map (fun z : ℤ_[l] => (z : ℚ_[l]))) v) ∧
      HasThetaPullbackDatum C' T π' A 0 := by
  have hMw : ∀ t, Mor k C' T₀ (fun V => pr t (π' V - π' C'.inf)) := fun t =>
    (morphism_equivariance_of_jacobian_action (hh := 0) hAu0 hDe hInducedJacobianMapProperty hPv hp hU hC₀ hC' hJ hT₀ hPwK hM ρ ρ' hAu hAu' u hu t (hpr t)).2.1
  choose a ha using fun t : Fin (r + 1) => QuotientAddGroup.mk_surjective (ι₀ (((c t : ℤ_[l]) : ℚ_[l]) • v))
  set ea : Fin (r + 1) → T₀.M := fun t => ∑ x, ε x • DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)) (a t) with hea
  have hK : ∀ t, HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V - π' C'.inf)) (ea t) 0 := fun t =>
    fR4_allK hAu0 hDe hInducedJacobianMapProperty hPv hKth hKtd hKtf hKta hKtb hKtc hneg hp hU hC₀ hC' hJ hT₀ hPwK hM ρ ρ' hAu hAu'
      u hu t (hpr t) ε (h0 t) (a t)
  have hcl : ∀ t, ZarhinThetaJacobians.cl T₀ (ea t) = ι₀ (((c t : ℤ_[l]) : ℚ_[l]) •
      ∑ x, (ε x : ℚ_[l]) • Matrix.mulVec ((Mt x⁻¹).map (fun z : ℤ_[l] => (z : ℚ_[l]))) v) := by
    intro t
    have h1 : ∀ x, ZarhinThetaJacobians.cl T₀ (DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)) (a t)) =
        ι₀ (((c t : ℤ_[l]) : ℚ_[l]) • Matrix.mulVec ((Mt x⁻¹).map (fun z : ℤ_[l] => (z : ℚ_[l]))) v) := by
      intro x
      rw [← hu x⁻¹ (a t) _ (degreeZeroDivisorPushHom_spec i _ (a t))]
      change u x⁻¹ (QuotientAddGroup.mk (a t)) = _
      rw [ha t, hMt, Matrix.mulVec_smul]
    simp only [hea, ZarhinThetaJacobians.cl, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul]
    simp only [ZarhinThetaJacobians.cl] at h1
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h1 x, ← map_zsmul]
    congr 1
    rw [← Int.cast_smul_eq_zsmul ℚ_[l], smul_comm]
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (∑ t, ι t (ZarhinThetaJacobians.cl T₀ (ea t)))
  refine ⟨A, ?_, hasThetaPullbackDatum_zero_of_cl_eq_sum hKtd hKtf hp hU hC' hT₀ hPwK hM hMw ea hK A hA⟩
  change QuotientAddGroup.mk A = _
  rw [hA]
  unfold cv
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hcl t]

end A

end PadicSections.G.Mv
