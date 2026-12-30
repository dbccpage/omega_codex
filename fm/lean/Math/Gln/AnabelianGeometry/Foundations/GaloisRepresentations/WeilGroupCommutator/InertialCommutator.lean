import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.CommutatorRelation
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 1000000 in
theorem commutatorInertial_holds (hN1 : N1) (hW2 : W2) (hG4 : G4) : CommutatorInertial := by
  have key : ∀ (K G V : Type) [Field K] [Group G] [AddCommMonoid V] [Module K V] (Q : G → Prop) (g0 : Option G → Module.End K V)
      (x y c : G) (u₂ u₃ : (Module.End K V)ˣ), (∀ x y, Q x → Q y → g0 (some (x * y)) = g0 (some x) * g0 (some y)) →
      u₂.1 = g0 (some x) → u₃.1 = g0 (some y) → Q x → Q y → Q (x * y * x⁻¹ * y⁻¹) → Q (y * x) → Q (x * y * x⁻¹ * y⁻¹ * c⁻¹) → Q c →
      (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1 = g0 (some (x * y * x⁻¹ * y⁻¹ * c⁻¹)) * g0 (some c) := by
    intro K G V _ _ _ _ Q g0 x y c u₂ u₃ hm hu₂ hu₃ hα hβ hγ hβα hi hc
    have h32 : (u₃ * u₂).1 = g0 (some (y * x)) := by rw [Units.val_mul, hu₂, hu₃, hm _ _ hβ hα]
    have h23 : (u₂ * u₃).1 = g0 (some (x * y)) := by rw [Units.val_mul, hu₂, hu₃, hm _ _ hα hβ]
    have hkey : g0 (some (x * y * x⁻¹ * y⁻¹)) * (u₃ * u₂).1 = (u₂ * u₃).1 := by
      have e : x * y * x⁻¹ * y⁻¹ * (y * x) = x * y := by group
      rw [h32, h23, ← hm _ _ hγ hβα, e]
    have hUγ : (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1 = g0 (some (x * y * x⁻¹ * y⁻¹)) := by
      have e : u₂ * u₃ * u₂⁻¹ * u₃⁻¹ = (u₂ * u₃) * (u₃ * u₂)⁻¹ := by group
      rw [e, Units.val_mul, ← hkey, mul_assoc (g0 _), Units.mul_inv, mul_one]
    have e : x * y * x⁻¹ * y⁻¹ * c⁻¹ * c = x * y * x⁻¹ * y⁻¹ := inv_mul_cancel_right _ _
    rw [hUγ, ← hm _ _ hi hc, e]
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0 Pp p σ σ' J
    hPm hPmap hp hpl hσ hσ' hIr h h' m₂ m₃ w₂ w₃ u₂ u₃ hh hh' hW₂ hW₃ hL₂ hL₃ hcI hu₂ hu₃
  have hNl : FieldPairCondition k₀ k := hGc.2.1
  have hIn0 : IsInertiaElement₄ k₀ (σ * σ' * σ⁻¹ * σ'⁻¹) := commutator_inertial hσ hσ'
  have hWm0 : IsInverseFrobeniusPowerLift k (σ * σ' * σ⁻¹ * σ'⁻¹) 0 := Wm_commutator_zero hNl hσ hσ'
  have hi' : IsIsometryFixingField k ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) := Gk_commutator_mul_commutator_inv hNl hσ hσ' hh hh'
  have hG4' := (hG4 l f r k ρ R Ω κ F B P b a ε E Y).2.2.2.2
  have hg := hG4' _ 0 hWm0
  refine Exists.elim hg fun gE hgE => ?_
  have hLg := hgE.1
  have hLf0 : E.C.LiftsCoefficientMap E.C ⇑(σ * σ' * σ⁻¹ * σ'⁻¹) ρ gE.1.toAddMonoidHom := by
    have e : (fun c => (σ * σ' * σ⁻¹ * σ'⁻¹) c ^ l ^ 0) = ⇑(σ * σ' * σ⁻¹ * σ'⁻¹) := by funext c; simp
    exact (congrArg (fun s => E.C.LiftsCoefficientMap E.C s ρ gE.1.toAddMonoidHom) e).mp hLg
  have hLi : E.C.LiftsCoefficientMap E.C ⇑((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) ρ (E.V.g ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹)).toAddMonoidHom := E.V.md.2.2.2.2 _ hi'
  have hgrp : ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) * (σ * σ' * σ⁻¹ * σ'⁻¹) * (σ' * h') * (σ * h) = (σ * h) * (σ' * h') := by group
  have hWrel : (w₂ * w₃ * w₂⁻¹ * w₃⁻¹).1 = E.V.g ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) * gE.1 := by
    exact commutator_eq_g_mul_unit hN1 hW2 E (σ * h) (σ' * h') (σ * σ' * σ⁻¹ * σ'⁻¹) ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) m₂ m₃ w₂ w₃ gE hIn0.1.1 hi'.1 hW₂ hW₃ hgrp hL₂ hL₃ hLf0 hLi
  have hα : IsIsometryFixingField k₀ (σ * h) := Gk_mul₂ hσ (Gk_of_le hNl.1 hh)
  have hβ : IsIsometryFixingField k₀ (σ' * h') := Gk_mul₂ hσ' (Gk_of_le hNl.1 hh')
  have hγ : IsIsometryFixingField k₀ ((σ * h) * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹) := Gk_mul₂ (Gk_mul₂ (Gk_mul₂ hα hβ) (Gk_inv₂ hα)) (Gk_inv₂ hβ)
  have hm := g0_mul₂ T b.j k₀ τ hGc.1 V0 g0 (fun v => (hg0 v).2)
  have hU := key ℚ_[l] (Au l) V0 (IsIsometryFixingField k₀) g0 (σ * h) (σ' * h') (σ * σ' * σ⁻¹ * σ'⁻¹) u₂ u₃ hm hu₂ hu₃ hα hβ hγ (Gk_mul₂ hβ hα)
    (Gk_of_le hNl.1 hi') hIn0.1
  exact ⟨hIn0, hWm0, hi', gE, hLf0, hWrel, hU⟩

end PadicSections.G.LocalCurveModels
