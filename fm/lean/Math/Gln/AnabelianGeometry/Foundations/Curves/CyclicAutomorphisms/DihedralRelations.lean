import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.FiniteOrder
noncomputable section
open Classical
namespace PadicSections.G.LtL_MC_C
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels PadicSections.G.LtL_MC_A PadicSections.G.LtL_MC_B

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem inv_mul_alg {ξ : Ω} (hξ : ξ ≠ 0) : algebraMap Ω F ξ⁻¹ * algebraMap Ω F ξ = 1 := by
  rw [← map_mul, inv_mul_cancel₀ hξ, map_one]

theorem commute_or_dihedral_of_scaling {z w : F} {ξ β : Ω} {ζ t : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (hS : IntermediateField.adjoin Ω {z, w} = ⊤)
    (hξ : ξ ≠ 0) (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (ht : FixesBaseScalesFibre z w t g β) :
    (g ξ = ξ → t.σ * ζ.σ = ζ.σ * t.σ) ∧ (g ξ = ξ⁻¹ → ζ.σ * t.σ * ζ.σ = t.σ) := by
  obtain ⟨h1, hz, hw⟩ := hζ
  obtain ⟨g1, gz, gw⟩ := ht
  have hi := inv_mul_alg (F := F) hξ
  refine ⟨fun hg => ext_equiv _ hS _ _ (fun c => ?_) (fun x hx => ?_), fun hg => ext_equiv _ hS _ _ (fun c => ?_) (fun x hx => ?_)⟩
  · show t.σ (ζ.σ _) = ζ.σ (t.σ _)
    rw [aut_algebraMap_eq_of_trivial_on_constants h1, fix_c h1]
  · show t.σ (ζ.σ x) = ζ.σ (t.σ x)
    rcases hx with h | h
    · rw [h, hz, gz, hz]
    · rw [Set.mem_singleton_iff.1 h, hw, map_mul, gw, g1, hg, map_mul, aut_algebraMap_eq_of_trivial_on_constants h1, hw]; ring
  · show ζ.σ (t.σ (ζ.σ _)) = t.σ _
    rw [aut_algebraMap_eq_of_trivial_on_constants h1, fix_c h1]
  · show ζ.σ (t.σ (ζ.σ x)) = t.σ x
    rcases hx with h | h
    · rw [h, hz, gz, hz]
    · rw [Set.mem_singleton_iff.1 h, hw, map_mul, gw, g1, hg, map_mul, map_mul, aut_algebraMap_eq_of_trivial_on_constants h1, aut_algebraMap_eq_of_trivial_on_constants h1, hw]
      linear_combination (algebraMap Ω F β * w) * hi

theorem rotation_fixes_inversion_apply {z w : F} {ξ y β : Ω} {ζ t : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (hz0 : z ≠ 0)
    (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (ht : ActsByTwistedInvolution y z w t g β) : ζ.σ (t.σ z) = t.σ z := by
  obtain ⟨h1, hz, hw⟩ := hζ
  obtain ⟨g1, gz, gw⟩ := ht
  have e : ζ.σ (t.σ z) * ζ.σ z = ζ.σ (algebraMap Ω F y) := by rw [← map_mul, gz]
  rw [aut_algebraMap_eq_of_trivial_on_constants h1, hz, ← gz] at e
  exact mul_right_cancel₀ hz0 e

theorem zeta_tw {z w : F} {ξ y β : Ω} {ζ t : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (hz0 : z ≠ 0) (hw0 : w ≠ 0) (hξ : ξ ≠ 0)
    (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (ht : ActsByTwistedInvolution y z w t g β) : ζ.σ (t.σ w) = algebraMap Ω F ξ⁻¹ * t.σ w := by
  have tz := rotation_fixes_inversion_apply hz0 hζ ht
  obtain ⟨h1, hz, hw⟩ := hζ
  obtain ⟨g1, gz, gw⟩ := ht
  have e : ζ.σ (t.σ w) * ζ.σ w = ζ.σ (algebraMap Ω F β * (t.σ z - 1) * (z - 1)) := by rw [← map_mul, gw]
  rw [map_mul, map_mul, map_sub, map_sub, map_one, tz, hz, aut_algebraMap_eq_of_trivial_on_constants h1, ← gw, hw] at e
  have hi := inv_mul_alg (F := F) hξ
  have e2 : (ζ.σ (t.σ w) * algebraMap Ω F ξ) * w = t.σ w * w := by rw [← e]; ring
  have e3 := mul_right_cancel₀ hw0 e2
  conv_rhs => rw [← e3]
  linear_combination (-(ζ.σ (t.σ w))) * hi

theorem commute_or_dihedral_of_inversion {z w : F} {ξ y β : Ω} {ζ t : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (hS : IntermediateField.adjoin Ω {z, w} = ⊤)
    (hz0 : z ≠ 0) (hw0 : w ≠ 0) (hξ : ξ ≠ 0) (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (ht : ActsByTwistedInvolution y z w t g β) :
    (g ξ = ξ⁻¹ → t.σ * ζ.σ = ζ.σ * t.σ) ∧ (g ξ = ξ → ζ.σ * t.σ * ζ.σ = t.σ) := by
  have tz := rotation_fixes_inversion_apply hz0 hζ ht
  have tw := zeta_tw hz0 hw0 hξ hζ ht
  obtain ⟨h1, hz, hw⟩ := hζ
  have g1 := ht.1
  have hi := inv_mul_alg (F := F) hξ
  refine ⟨fun hg => ext_equiv _ hS _ _ (fun c => ?_) (fun x hx => ?_), fun hg => ext_equiv _ hS _ _ (fun c => ?_) (fun x hx => ?_)⟩
  · show t.σ (ζ.σ _) = ζ.σ (t.σ _)
    rw [aut_algebraMap_eq_of_trivial_on_constants h1, fix_c h1]
  · show t.σ (ζ.σ x) = ζ.σ (t.σ x)
    rcases hx with h | h
    · rw [h, hz, tz]
    · rw [Set.mem_singleton_iff.1 h, hw, map_mul, g1, hg, tw]
  · show ζ.σ (t.σ (ζ.σ _)) = t.σ _
    rw [aut_algebraMap_eq_of_trivial_on_constants h1, fix_c h1]
  · show ζ.σ (t.σ (ζ.σ x)) = t.σ x
    rcases hx with h | h
    · rw [h, hz, tz]
    · rw [Set.mem_singleton_iff.1 h, hw, map_mul, g1, hg, map_mul, aut_algebraMap_eq_of_trivial_on_constants h1, tw]
      linear_combination (t.σ w) * (by rw [← map_mul, mul_inv_cancel₀ hξ, map_one] : algebraMap Ω F ξ * algebraMap Ω F ξ⁻¹ = 1)

end PadicSections.G.LtL_MC_C
