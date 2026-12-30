import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.DihedralRelations
noncomputable section
open Classical
namespace PadicSections.G.LtL_MC_G
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels PadicSections.G.LtL_MC_A PadicSections.G.LtL_MC_B PadicSections.G.LtL_MC_C

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem scaling_mul_eq_pow_mul {z w : F} {ξ β : Ω} {ζ t : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (hS : IntermediateField.adjoin Ω {z, w} = ⊤)
    (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (ht : FixesBaseScalesFibre z w t g β) (c : ℕ) (hc : ξ ^ c = g ξ) : t.σ * ζ.σ = ζ.σ ^ c * t.σ := by
  obtain ⟨pz, pw, pc⟩ := pow_gen hζ c
  obtain ⟨h1, hz, hw⟩ := hζ
  obtain ⟨g1, gz, gw⟩ := ht
  refine ext_equiv _ hS _ _ (fun d => ?_) (fun x hx => ?_)
  · show t.σ (ζ.σ _) = (ζ.σ ^ c) (t.σ _)
    rw [aut_algebraMap_eq_of_trivial_on_constants h1]
    obtain ⟨d', hd⟩ := t.keep d
    rw [hd, pc]
  · show t.σ (ζ.σ x) = (ζ.σ ^ c) (t.σ x)
    rcases hx with h | h
    · rw [h, hz, gz, pz]
    · rw [Set.mem_singleton_iff.1 h, hw, map_mul, gw, g1, map_mul, pc, pw, hc]; ring

theorem pow_tw {z w : F} {ξ y β : Ω} {ζ t : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (hz0 : z ≠ 0) (hw0 : w ≠ 0) (hξ : ξ ≠ 0)
    (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (ht : ActsByTwistedInvolution y z w t g β) (n : ℕ) :
    (ζ.σ ^ n) (t.σ z) = t.σ z ∧ (ζ.σ ^ n) (t.σ w) = algebraMap Ω F (ξ⁻¹ ^ n) * t.σ w := by
  have tz := rotation_fixes_inversion_apply hz0 hζ ht
  have tw := zeta_tw hz0 hw0 hξ hζ ht
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; show (ζ.σ ^ n) (ζ.σ _) = _; rw [tz, a]
    · rw [pow_succ]; show (ζ.σ ^ n) (ζ.σ _) = _
      rw [tw, map_mul, b, (pow_gen hζ n).2.2, pow_succ, map_mul]; ring

theorem inversion_mul_eq_pow_mul {z w : F} {ξ y β : Ω} {ζ t : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} (hS : IntermediateField.adjoin Ω {z, w} = ⊤)
    (hz0 : z ≠ 0) (hw0 : w ≠ 0) (hξ : ξ ≠ 0) (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (ht : ActsByTwistedInvolution y z w t g β) (c : ℕ) (hc : ξ ^ c = (g ξ)⁻¹) :
    t.σ * ζ.σ = ζ.σ ^ c * t.σ := by
  obtain ⟨qz, qw⟩ := pow_tw hz0 hw0 hξ hζ ht c
  obtain ⟨pz, pw, pc⟩ := pow_gen hζ c
  obtain ⟨h1, hz, hw⟩ := hζ
  have g1 := ht.1
  refine ext_equiv _ hS _ _ (fun d => ?_) (fun x hx => ?_)
  · show t.σ (ζ.σ _) = (ζ.σ ^ c) (t.σ _)
    rw [aut_algebraMap_eq_of_trivial_on_constants h1]
    obtain ⟨d', hd⟩ := t.keep d
    rw [hd, pc]
  · show t.σ (ζ.σ x) = (ζ.σ ^ c) (t.σ x)
    rcases hx with h | h
    · rw [h, hz, qz]
    · rw [Set.mem_singleton_iff.1 h, hw, map_mul, g1, qw, inv_pow, hc, inv_inv]

end PadicSections.G.LtL_MC_G
