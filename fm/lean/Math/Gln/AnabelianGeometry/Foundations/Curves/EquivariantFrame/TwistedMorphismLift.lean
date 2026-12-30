import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ThetaDivisorTranslation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ComposedMorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_hasThetaPullbackDatum_sum_jacobianPushHom (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKtb : Ktb) (hKta : Kta) {p : ℕ} {k Ω : Type}
    [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C₀ C : Cv k Ω} (hC₀ : C₀.IsCurveModelWithThetaCharacteristic)
    (hC : C.IsCurveModel) {T₀ T : ThetaVarietyData k Ω} {Φ : C₀.Frm} {d : C₀.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C₀.F) →+ Additive Ωˣ}
    {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)} (hJ : C₀.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (hT₀ : T₀.IsThetaVariety p k C₀.g)
    {hh : ℕ} (hT : T.IsThetaVariety p k hh) {r : ℕ} {ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T}
    {pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀} (hPw : Pw k T₀ T ι pr) (hPwK : PwK k T₀ T ι pr)
    (γ : C₀.F ≃ₐ[Ω] C₀.F) (hγ : γ ∈ RationalAutomorphisms k C₀) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π)
    (a : T.M) (E : C.Dv) (hK : HasThetaPullbackDatum C T π a E) :
    Mor k C T (fun V => ∑ t, ι t (JacobianPushHom hJ (ka γ) (pr t (π V)))) ∧
    ∃ A : T.M, HasThetaPullbackDatum C T (fun V => ∑ t, ι t (JacobianPushHom hJ (ka γ) (pr t (π V)))) A E := by
  have A1 := hInducedJacobianMapProperty p k k Ω hp hU C₀ hC₀.1 hC₀ T₀ Φ d η i hJ hT₀ γ hγ (DegreeZeroDivisorPushHom i (ka γ))
    (DegreeZeroDivisorPushHom i (ka γ⁻¹)) (JacobianPushHom hJ (ka γ)) (JacobianPushHom hJ (ka γ⁻¹))
    (degreeZeroDivisorPushHom_spec i _) (degreeZeroDivisorPushHom_spec i _) (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)
  have hHom := A1.1.1
  choose a₀ ha₀ using fun t => QuotientAddGroup.mk_surjective (pr t (ZarhinThetaJacobians.cl T a))
  have ha₀' : ∀ t, ZarhinThetaJacobians.cl T₀ (a₀ t) = pr t (ZarhinThetaJacobians.cl T a) := ha₀
  have hsum : ZarhinThetaJacobians.cl T a = ∑ t, ι t (ZarhinThetaJacobians.cl T₀ (a₀ t)) := by
    simp only [ha₀']; exact (hPw.2.2 _).symm
  have hMt := (hPwK.1 C π a₀ a (fun _ => 0) hC hM hsum).1
  have hKt := fun t => hKta p k k Ω hp hU C hC C₀.g T₀ hT₀ _ (hMt t) (a₀ t)
  choose D _ e he using hKt
  have hKsum : HasThetaPullbackDatum C T π a (∑ t, D t) :=
    (hPwK.1 C π a₀ a D hC hM hsum).2 (fun t => ⟨e t, (he t).1⟩)
  have hprin : (∑ t, D t) - E ∈ B.Prin Ω C.F :=
    ((hKtb p k k Ω hp hU C hC hh T hT π hM a _ hKsum).2 E).mp hK
  have hMU : Mor k C T (fun V => ∑ t, ι t (JacobianPushHom hJ (ka γ) (pr t (π V)))) :=
    hPwK.2 C (fun t V => JacobianPushHom hJ (ka γ) (pr t (π V))) hC
      (fun t => mor_jacobianPushHom_comp hAu0 hDe hp hU hC₀.1 hJ hT₀ γ hγ hHom (hMt t))
  refine ⟨hMU, ?_⟩
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective
    (∑ t, ι t (ZarhinThetaJacobians.cl T₀ (DegreeZeroDivisorPushHom i (ka γ) (a₀ t))))
  have hcomp : ∀ t, (⇑(pr t) ∘ fun V => ∑ s, ι s (JacobianPushHom hJ (ka γ) (pr s (π V)))) =
      JacobianPushHom hJ (ka γ) ∘ (⇑(pr t) ∘ π) := by
    intro t; funext V
    simp only [Function.comp_apply, map_sum, hPw.2.1]
    simp
  have hKU := (hPwK.1 C _ (fun t => DegreeZeroDivisorPushHom i (ka γ) (a₀ t)) A D hC hMU hA).2 (fun t => by
    rw [hcomp t]
    exact A1.2.2 C hC _ (a₀ t) (D t) ⟨e t, (he t).1⟩)
  exact ⟨A, ((hKtb p k k Ω hp hU C hC hh T hT _ hMU A _ hKU).2 E).mpr hprin⟩

end PadicSections.G.Mv
