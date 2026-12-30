import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ThetaDivisorPointSums
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.PointAtInfinityRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem morphism_equivariant_on_classes {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C₀ C' : Cv k Ω} (hC₀ : C₀.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModel) {T₀ : ThetaVarietyData k Ω} {Φ : C₀.Frm} {d : C₀.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C₀.F) →+ Additive Ωˣ} {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)}
    (hJ : C₀.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (hT₀ : T₀.IsThetaVariety p k C₀.g) {hh : ℕ} {T : ThetaVarietyData k Ω}
    {r : ℕ} {ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T} {pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀}
    (hPwK : PwK k T₀ T ι pr) {π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C' T π')
    {G : Type} [Group G] [Fintype G] (ρ : G →* (C₀.F ≃ₐ[Ω] C₀.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C₀) (hAu' : ∀ g, ρ' g ∈ RationalAutomorphisms k C') (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hu : ∀ (x : G) (X X₁ : T₀.M), (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ x)) (i X : C₀.Dv) →
      u x (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₀ X₁) (t : Fin (r + 1))
    (hpr : ∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T₀.M), pr t (π' V - π' V') = ZarhinThetaJacobians.cl T₀ X →
      (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ g)) (i X : C₀.Dv) →
      pr t (π' (B.HPlace.push (ka (ρ' g)) V) - π' (B.HPlace.push (ka (ρ' g)) V')) = ZarhinThetaJacobians.cl T₀ X₁) :
    ∀ (g : G) (V V' : C'.CurvePlace₂),
      pr t (π' (B.HPlace.push (ka (ρ' g)) V) - π' C'.inf) - pr t (π' (B.HPlace.push (ka (ρ' g)) V') - π' C'.inf) =
        u g (pr t (π' V - π' C'.inf) - pr t (π' V' - π' C'.inf)) := by
  intro g V V'
  obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (pr t (π' V - π' V'))
  have h1 := hpr g V V' Y (DegreeZeroDivisorPushHom i (ka (ρ g)) Y) hY.symm (degreeZeroDivisorPushHom_spec i _ Y)
  have h2 := hu g Y _ (degreeZeroDivisorPushHom_spec i (ka (ρ g)) Y)
  rw [← map_sub, ← map_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, h1, ← h2]
  congr 1

theorem morphism_equivariance_of_jacobian_action (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hPv : PlaceDivisorSecondStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C₀ C' : Cv k Ω} (hC₀ : C₀.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModel) {T₀ : ThetaVarietyData k Ω} {Φ : C₀.Frm} {d : C₀.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C₀.F) →+ Additive Ωˣ} {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)}
    (hJ : C₀.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (hT₀ : T₀.IsThetaVariety p k C₀.g) {hh : ℕ} {T : ThetaVarietyData k Ω}
    {r : ℕ} {ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T} {pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀}
    (hPwK : PwK k T₀ T ι pr) {π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C' T π')
    {G : Type} [Group G] [Fintype G] (ρ : G →* (C₀.F ≃ₐ[Ω] C₀.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C₀) (hAu' : ∀ g, ρ' g ∈ RationalAutomorphisms k C') (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hu : ∀ (x : G) (X X₁ : T₀.M), (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ x)) (i X : C₀.Dv) →
      u x (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₀ X₁) (t : Fin (r + 1))
    (hpr : ∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T₀.M), pr t (π' V - π' V') = ZarhinThetaJacobians.cl T₀ X →
      (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ g)) (i X : C₀.Dv) →
      pr t (π' (B.HPlace.push (ka (ρ' g)) V) - π' (B.HPlace.push (ka (ρ' g)) V')) = ZarhinThetaJacobians.cl T₀ X₁) :
    Mor k C' T₀ (fun V => pr t (π' V)) ∧ Mor k C' T₀ (fun V => pr t (π' V - π' C'.inf)) ∧
    (∀ x, u x = JacobianPushHom hJ (ka (ρ x))) ∧
    ∀ ε : G → ℤ, Mor k C' T₀ (fun V => ∑ x, ε x • u x (pr t (π' V - π' C'.inf))) := by
  have hk : IsAlgClosedFiniteTrdeg (k0 k k Ω) := PadicSections.G.SectionZeroSetInvariance.cl_k0 hU
  have hinf := pointField_inf_le_baseField hPv hp hU C' hC'
  have huJ : ∀ x, u x = JacobianPushHom hJ (ka (ρ x)) := fun x => by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective z
    change u x (ZarhinThetaJacobians.cl T₀ X) = JacobianPushHom hJ (ka (ρ x)) (ZarhinThetaJacobians.cl T₀ X)
    rw [hu x X _ (degreeZeroDivisorPushHom_spec i _ X), jacobianPushHom_cl]
  have hMt : Mor k C' T₀ (fun V => pr t (π' V)) :=
    (hPwK.1 C' π' (fun _ => 0) 0 (fun _ => 0) hC' hM (by simp)).1 t
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (pr t (π' C'.inf))
  have hfly : T₀.fl y ≤ k0 k k Ω := ((hMt C'.inf y hy.symm).1).trans hinf
  obtain ⟨lam, hlam, hfx⟩ := hT₀.o6b _ hk y hfly
  have hcy : ZarhinThetaJacobians.cl T₀ (y + lam) = pr t (π' C'.inf) := by
    rw [← hy]; exact QuotientAddGroup.eq.2 (by simpa using T₀.Λ.neg_mem hlam)
  have hfl0 : T₀.fl (y + lam) ≤ k0 k k Ω :=
    (fl_le_of_sub_mem_lattice hT₀ _ y (by simpa using hlam)).trans hfly
  have hMc := mor_const₂ hT₀ hk C' (y + lam) hfx hfl0
  have hMw : Mor k C' T₀ (fun V => pr t (π' V - π' C'.inf)) := by
    have hn := IntegerMultipleMorphism.morphism_zsmul hT₀ (-1) hMc
    have := MorphismAddition.mor_add hT₀ hMt hn
    convert this using 1
    funext V
    simp [hcy, sub_eq_add_neg]
  refine ⟨hMt, hMw, huJ, fun ε => ?_⟩
  have hHom : ∀ x, JacobianPushHom hJ (ka (ρ x)) ∈ ZarhinThetaJacobians.Hom k T₀ T₀ := fun x =>
    (hInducedJacobianMapProperty p k k Ω hp hU C₀ hC₀.1 hC₀ T₀ Φ d η i hJ hT₀ (ρ x) (hAu x) (DegreeZeroDivisorPushHom i (ka (ρ x)))
      (DegreeZeroDivisorPushHom i (ka (ρ x)⁻¹)) (JacobianPushHom hJ (ka (ρ x))) (JacobianPushHom hJ (ka (ρ x)⁻¹))
      (degreeZeroDivisorPushHom_spec i _) (degreeZeroDivisorPushHom_spec i _) (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)).1.1
  refine mor_finset_sum hT₀ Finset.univ _ (fun x => ?_)
  have h1 := mor_jacobianPushHom_comp hAu0 hDe hp hU hC₀.1 hJ hT₀ (ρ x) (hAu x) (hHom x) hMw
  have h2 := IntegerMultipleMorphism.morphism_zsmul hT₀ (ε x) h1
  convert h2 using 1
  funext V
  simp [huJ x]

end A

end PadicSections.G.Mv
