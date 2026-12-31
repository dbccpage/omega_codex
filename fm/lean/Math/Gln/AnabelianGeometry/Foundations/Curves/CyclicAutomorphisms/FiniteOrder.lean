import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.Extensionality
noncomputable section
open Classical
namespace PadicSections.G.LtL_MC_B
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels PadicSections.G.LtL_MC_A

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem keep_c (s : ConstantPreservingAut₃ Ω F) (c : Ω) : ∃ c', s.σ (algebraMap Ω F c) = algebraMap Ω F c' := s.keep c

theorem fix_c {ζ : ConstantPreservingAut₃ Ω F} (h : OnK ζ 1) (s : ConstantPreservingAut₃ Ω F) (c : Ω) :
    ζ.σ (s.σ (algebraMap Ω F c)) = s.σ (algebraMap Ω F c) := by
  obtain ⟨c', hc⟩ := s.keep c
  rw [hc, aut_algebraMap_eq_of_trivial_on_constants h]

theorem commute_of_fixes_generators {z w : F} {ξ : Ω} {ζ : ConstantPreservingAut₃ Ω F} (hS : IntermediateField.adjoin Ω {z, w} = ⊤) (hζ : FixesBaseScalesFibre z w ζ 1 ξ)
    (s : ConstantPreservingAut₃ Ω F) (hs : Fx {z, w, algebraMap Ω F ξ} s) : s.σ * ζ.σ = ζ.σ * s.σ := by
  obtain ⟨h1, hz, hw⟩ := hζ
  have sz : s.σ z = z := hs z (by simp)
  have sw : s.σ w = w := hs w (by simp)
  have sξ : s.σ (algebraMap Ω F ξ) = algebraMap Ω F ξ := hs _ (by simp)
  refine ext_equiv _ hS _ _ (fun c => ?_) (fun x hx => ?_)
  · show s.σ (ζ.σ _) = ζ.σ (s.σ _)
    rw [aut_algebraMap_eq_of_trivial_on_constants h1, fix_c h1]
  · show s.σ (ζ.σ x) = ζ.σ (s.σ x)
    rcases hx with rfl | rfl
    · rw [hz, sz, hz]
    · rw [hw, map_mul, sξ, sw, hw]

theorem pow_gen {z w : F} {ξ : Ω} {ζ : ConstantPreservingAut₃ Ω F} (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (n : ℕ) :
    (ζ.σ ^ n) z = z ∧ (ζ.σ ^ n) w = algebraMap Ω F (ξ ^ n) * w ∧ ∀ c, (ζ.σ ^ n) (algebraMap Ω F c) = algebraMap Ω F c := by
  obtain ⟨h1, hz, hw⟩ := hζ
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    refine ⟨?_, ?_, fun d => ?_⟩
    · rw [pow_succ]; show (ζ.σ ^ n) (ζ.σ z) = z; rw [hz, a]
    · rw [pow_succ]; show (ζ.σ ^ n) (ζ.σ w) = _; rw [hw, map_mul, c, b, pow_succ, map_mul]; ring
    · rw [pow_succ]; show (ζ.σ ^ n) (ζ.σ _) = _; rw [aut_algebraMap_eq_of_trivial_on_constants h1, c]

theorem pow_one_of {z w : F} {ξ : Ω} {ζ : ConstantPreservingAut₃ Ω F} (hS : IntermediateField.adjoin Ω {z, w} = ⊤) (hζ : FixesBaseScalesFibre z w ζ 1 ξ)
    (n : ℕ) (hn : ξ ^ n = 1) : ζ.σ ^ n = 1 := by
  obtain ⟨a, b, c⟩ := pow_gen hζ n
  refine ext_equiv _ hS _ _ (fun d => ?_) (fun x hx => ?_)
  · rw [c]; rfl
  · rcases hx with rfl | rfl
    · rw [a]; rfl
    · rw [b, hn, map_one, one_mul]; rfl

end PadicSections.G.LtL_MC_B
