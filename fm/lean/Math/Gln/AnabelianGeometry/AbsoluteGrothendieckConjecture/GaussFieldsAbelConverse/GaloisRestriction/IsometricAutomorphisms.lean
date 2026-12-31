import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.Main

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.Gal

variable {p : ℕ} [Fact p.Prime]

theorem re_smul_coe (u : padicInertiaSubgroup p) (z : ℂ_[p]) : u • z = (u : padicAbsGaloisGroup p) • z := rfl

theorem re_act (τ : ℂ_[p] ≃+* ℂ_[p]) (hτ : ∀ z, ‖τ z‖ = ‖z‖)
    (hK : ∀ z ∈ completedMaxUnramified p, τ z = z) : ∃ σ : padicInertiaSubgroup p, ∀ z : ℂ_[p], σ • z = τ z := by
  let ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p] :=
    { toRingHom := (τ : ℂ_[p] →+* ℂ_[p]).comp (algebraicOverUnramifiedClosure p).val.toRingHom
      commutes' := fun c => hK _ c.2 }
  obtain ⟨σ, hσ⟩ := exists_inertia_smul_eq_algHom ψ
  refine ⟨σ, fun z => ?_⟩
  have hc1 : Continuous fun z : ℂ_[p] => σ • z := galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p)
  have hc2 : Continuous fun z : ℂ_[p] => τ z :=
    (AddMonoidHomClass.isometry_of_norm τ hτ).continuous
  have heq : (fun z : ℂ_[p] => σ • z) = fun z => τ z := by
    refine UniformSpace.Completion.denseRange_coe.equalizer hc1 hc2 ?_
    funext a
    exact hσ ⟨(a : ℂ_[p]), coe_mem_algebraicOverUnramifiedClosure a⟩
  exact congrFun heq z

end AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

end
