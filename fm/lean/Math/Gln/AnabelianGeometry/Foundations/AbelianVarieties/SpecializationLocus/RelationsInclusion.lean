import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.Homogenization

noncomputable section

open Classical

namespace PadicSections.G.SpecializationKernel

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.HomogenizedFunction

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h : ℕ} {T : ThetaVarietyData K Ω}

theorem to_unique {s : Sp Ω} {a b b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨ha', rfl⟩ := h2
  rfl

theorem to_ne_zero {s : Sp Ω} {a b : Ω} (ha : a ∈ s.w) (ha0 : a ≠ 0) (h1 : s.SpecializesTo₂ a⁻¹ b) : b ≠ 0 := by
  obtain ⟨hi, rfl⟩ := h1
  intro h0
  have e : s.ρ ⟨a⁻¹, hi⟩ * s.ρ ⟨a, ha⟩ = 1 := by
    rw [← map_mul]
    have : (⟨a⁻¹, hi⟩ : s.w) * ⟨a, ha⟩ = 1 := Subtype.ext (by simp [ha0])
    rw [this, map_one]
  rw [h0, zero_mul] at e
  exact zero_ne_one e

theorem ker_le (hS0a : S0a) (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {m : ℕ} (hm : 2 ≤ m) {N : ℕ} {ψ : Fin N → T.M → Ω} (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) (m ^ 2) 0)
    (j : Fin N) {x y : T.M} (hx : ψ j x ≠ 0) (hy : ψ j y ≠ 0)
    (hall : ∀ (n : ℕ) (A : T.M) (f : T.M → Ω), 2 ≤ n → T.IsFixedOverSubfield (k0 K k Ω) A → f ∈ T.Sec (k0 K k Ω) n A →
      f x = 0 → f y = 0) (P : MvPolynomial (Fin N) (k0 K k Ω))
    (hP : MvPolynomial.aeval (fun i => ψ i x / ψ j x) P = 0) :
    MvPolynomial.aeval (fun i => ψ i y / ψ j y) P = 0 := by
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  set d := max 1 P.totalDegree
  have hd : 1 ≤ d := le_max_left _ _
  have hdP : P.totalDegree ≤ d := le_max_right _ _
  have hmem := homogenization_mem_sections hS0a hS0d hp hU hT hm hψ j hd P hdP
  have hfx : homogenization₂ ψ j d P x = 0 := by rw [homogenization_apply ψ j P hdP x hx, hP, mul_zero]
  have hfy := hall _ 0 _ (by nlinarith) h0 hmem hfx
  rw [homogenization_apply ψ j P hdP y hy] at hfy
  exact (mul_eq_zero.mp hfy).resolve_left (pow_ne_zero _ hy)

end PadicSections.G.SpecializationKernel
