import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.FixedElementExistence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.MorphismSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem fR4_allK (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hPv : PlaceDivisorSecondStatement) (hKth : Kth) (hKtd : Ktd) (hKtf : Ktf)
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
    (ε : G → ℤ) (h0 : ∀ V : C'.CurvePlace₂, ∑ x, ε x • u x (pr t (π' V - π' C'.inf)) = 0) (a : T₀.M) :
    HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V - π' C'.inf)) (∑ x, ε x • DegreeZeroDivisorPushHom i (ka (ρ x⁻¹)) a) 0 := by
  obtain ⟨-, hMw, -, hMe⟩ := morphism_equivariance_of_jacobian_action (hh := 0) hAu0 hDe hInducedJacobianMapProperty hPv hp hU hC₀ hC' hJ hT₀ hPwK hM ρ ρ' hAu hAu' u hu t hpr
  obtain ⟨D₀, -, e₀, hv₀, -⟩ := hKta p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ hMw a
  have hK0 : HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V - π' C'.inf)) a D₀ := ⟨e₀, hv₀⟩
  obtain ⟨hKe, hKw⟩ := fR4_L34 hAu0 hDe hInducedJacobianMapProperty hPv hKth hKtd hKtf hKta hKtb hKtc hneg hp hU hC₀ hC' hJ hT₀
    hPwK hM ρ ρ' hAu hAu' u hu t hpr ε a D₀ hK0
  have hz : (fun V => ∑ x, ε x • u x (pr t (π' V - π' C'.inf))) = fun _ => (0 : ZarhinThetaJacobians.ThetaQuotientGroup T₀) := funext h0
  have hM0 : Mor k C' T₀ (fun _ => (0 : ZarhinThetaJacobians.ThetaQuotientGroup T₀)) := hz ▸ hMe ε
  rw [hz] at hKe
  have hk0 := hasThetaPullbackDatum_zero_map hKtf hp hU hC' hT₀ a
  have hP := ((hKtb p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ hM0 a 0 hk0).2 _).mp hKe
  refine ((hKtb p k k Ω hp hU C' hC' C₀.g T₀ hT₀ _ hMw _ _ hKw).2 0).mpr ?_
  rw [sub_zero]
  simpa using neg_mem hP

end A

end PadicSections.G.Mv
