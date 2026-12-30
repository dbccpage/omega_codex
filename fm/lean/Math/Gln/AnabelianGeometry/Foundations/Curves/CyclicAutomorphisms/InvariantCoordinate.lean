import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.SignDichotomy
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LtL_MC_J
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels PadicSections.G.LtL_MC_C PadicSections.G.LtL_MC_I

variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem fixesSubfield_mul {k : FinitePadicSubfield l} {σ σ' : Au l} (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun x => by rw [show (σ * σ') x = σ (σ' x) from rfl, h.1, h'.1],
    fun a ha => by rw [show (σ * σ') a = σ (σ' a) from rfl, h'.2 a ha, h.2 a ha]⟩

theorem exists_transcendental_fixed {k₀ : FinitePadicSubfield l} {j : Ω →+* ℂ_[l]} {τ : Au l → ConstantPreservingAut₃ Ω F} (hAc : Ac j k₀ τ) {y ξ : Ω} {z w : F} {ζ : ConstantPreservingAut₃ Ω F}
    (hz : Transcendental Ω z) (hζ : FixesBaseScalesFibre z w ζ 1 ξ)
    (hτ : ∀ σ, IsIsometryFixingField k₀ σ → ∃ g β, FixesBaseScalesFibre z w (τ σ) g β ∨ ActsByTwistedInvolution y z w (τ σ) g β) :
    ∃ t : F, Transcendental Ω t ∧ ζ.σ t = t ∧ ∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ t = t := by
  have hz0 : z ≠ 0 := by rw [← map_zero (algebraMap Ω F)]; exact ne_const hz 0
  have hff := hAc.ff.2.1
  by_cases hex : ∃ σ0, IsIsometryFixingField k₀ σ0 ∧ (τ σ0).σ z ≠ z
  · obtain ⟨σ0, hσ0, hne⟩ := hex
    obtain ⟨g0, β0, h0⟩ := hτ σ0 hσ0
    have hti : ActsByTwistedInvolution y z w (τ σ0) g0 β0 := h0.resolve_left (fun h => hne h.2.1)
    have hu0 : (τ σ0).σ z * z = algebraMap Ω F y := hti.2.1
    have hdich : ∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ z = z ∨ (τ σ).σ z = (τ σ0).σ z := by
      intro σ hσ
      obtain ⟨g, β, h⟩ := hτ σ hσ
      rcases h with h | h
      · exact Or.inl h.2.1
      · exact Or.inr (mul_right_cancel₀ hz0 (h.2.1.trans hu0.symm))
    refine ⟨z + (τ σ0).σ z, ?_, ?_, ?_⟩
    · intro halg
      obtain ⟨a, ha⟩ := hff.2.2 _ halg
      apply hz
      refine ⟨X ^ 2 - C a * X + C y, fun h => ?_, ?_⟩
      · have := congrArg (fun p : Polynomial Ω => p.coeff 2) h
        simp at this
      · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
        rw [ha, ← hu0]; ring
    · rw [map_add, hζ.2.1, rotation_fixes_inversion_apply hz0 hζ hti]
    · intro σ hσ
      have hv : (τ σ).σ ((τ σ0).σ z) = (τ (σ * σ0)).σ z := by rw [hAc.mul σ σ0 hσ hσ0]; rfl
      rw [map_add]
      rcases hdich σ hσ with h1 | h1 <;> rcases hdich _ (fixesSubfield_mul hσ hσ0) with h2 | h2
      · exfalso; apply hne; apply (τ σ).σ.injective; rw [hv, h2, h1]
      · rw [h1, hv, h2]
      · rw [h1, hv, h2, add_comm]
      · exfalso; apply hne; apply (τ σ).σ.injective; rw [hv, h2, h1]
  · push_neg at hex
    exact ⟨z, hz, hζ.2.1, hex⟩

end PadicSections.G.LtL_MC_J
