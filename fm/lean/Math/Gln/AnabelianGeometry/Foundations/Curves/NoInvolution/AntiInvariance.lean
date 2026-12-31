import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.MorphismSums
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ThetaDivisorPush
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.AntiInvarianceStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PushInverseAntiInvariance

theorem push_push_inv {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C : Cv k Ω}
    (s : B.ConstantPreservingAut₃ Ω C.F) (X : C.Dv) : B.HDiv.push s (B.HDiv.push s.inv X) = X := by
  unfold B.HDiv.push
  simp only [Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have e : (B.HPlace.push s ∘ B.HPlace.push s.inv) = id := funext fun V => B.HPlace.push_inv s V
  rw [e, Finsupp.mapDomain_id]

theorem kummerDivisorAntiInvariance_of (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKth : Kth) (hKtd : Ktd) (hKtf : Ktf) (hKtb : Ktb)
    (hKta : Kta) (hKtc : Ktc) : AntiInvariantClasses.KummerDivisorAntiInvariance := by
  intro p k Ω _ _ _ hp hU C hC h T hT π hπ γ hγ N c hN hc A D hK
  obtain ⟨D₀, -, e₀, hKv₀⟩ := hKta p k k Ω hp hU C hC h T hT π hπ A
  have hK₀ : HasThetaPullbackDatum C T π A D₀ := ⟨e₀, hKv₀.1⟩
  have hKN := PullbackClassDivisibility.kcN hKtc hKtf hp hU C hC h T hT π hπ hK₀ N
  have hDD : D - N • D₀ ∈ B.Prin Ω C.F :=
    ((hKtb p k k Ω hp hU C hC h T hT π hπ _ D hK).2 _).1 hKN
  set ψ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T := fun V => π (B.HPlace.push (ka γ) V) with hψdef
  have hψ : Mor k C T ψ := mor_comp_place_push hAu0 hDe hp hU hC γ hγ hπ
  have hKψ := kc_comp_push hKth hp hU hC γ hT hπ A D₀ hK₀
  obtain ⟨e₁, c₁, h₁⟩ := hK₀
  obtain ⟨e₂, c₂, h₂⟩ := hKψ
  obtain ⟨e₃, c₃, h₃, -⟩ := hKtd p k k Ω hp hU C hC h T hT π hπ ψ hψ A _ _ e₁ e₂ c₁ c₂ h₁ h₂
  have hKs : HasThetaPullbackDatum C T (π + ψ) A (D₀ + B.HDiv.push (ka γ).inv D₀) := ⟨e₃, c₃, h₃⟩
  have hMs : Mor k C T (π + ψ) := MorphismAddition.mor_add hT hπ hψ
  have hKz := pullbackClass_zsmul hKtf hp hU hC hT hMs hKs (N : ℤ)
  have hMz := IntegerMultipleMorphism.morphism_zsmul hT (N : ℤ) hMs
  have hconst : (fun V => (N : ℤ) • (π + ψ) V) = fun _ => c := by
    funext V
    rw [natCast_zsmul]
    exact hc V
  rw [hconst] at hKz hMz
  have hK0 := hKtf p k k Ω hp hU C hC h T hT _ hMz A (Or.inr ⟨c, fun _ => rfl⟩)
  have hP := ((hKtb p k k Ω hp hU C hC h T hT _ hMz A _ hKz).2 0).1 hK0
  rw [sub_zero, natCast_zsmul] at hP
  have hP' := B.push_mem_Prin (ka γ) hP
  rw [map_nsmul, map_add, push_push_inv] at hP'
  have e : B.HDiv.push (ka γ) D + D = (B.HDiv.push (ka γ) (D - N • D₀) + (D - N • D₀)) +
      N • (B.HDiv.push (ka γ) D₀ + D₀) := by
    rw [map_sub, map_nsmul, smul_add]
    abel
  rw [e]
  exact (B.Prin Ω C.F).add_mem ((B.Prin Ω C.F).add_mem (B.push_mem_Prin (ka γ) hDD) hDD) hP'

end PushInverseAntiInvariance

end PadicSections.G.Mv
