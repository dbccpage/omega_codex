import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem valuation_eq_one_iff_mem_and_inv_mem₅ {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  constructor
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (A.valuation_le_one_iff x).1 h.le, (A.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨h0, h1, h2⟩
    have a1 := (A.valuation_le_one_iff x).2 h1
    have a2 := (A.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at a2
    have hv : A.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hv)).1 a2)

variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ]

theorem gs_map_iff_gs_comap (b : ConstantFieldWithResidueMap l Ω κ) {F' F'' : Type} [Field F'] [Field F''] [Algebra Ω F'] [Algebra Ω F'']
    (f : F' →ₐ[Ω] F'') (t : F') (W : ValuationSubring F'') :
    LiesOverGaussPoint₂ b (f t) W ↔ LiesOverGaussPoint₂ b t (W.comap f.toRingHom) := by
  unfold LiesOverGaussPoint₂
  have e1 : ∀ c, algebraMap Ω F' c ∈ W.comap f.toRingHom ↔ algebraMap Ω F'' c ∈ W := by
    intro c; rw [ValuationSubring.mem_comap]; simp
  have e2 : ∀ c, (W.comap f.toRingHom).valuation (t - algebraMap Ω F' c) = 1 ↔ W.valuation (f t - algebraMap Ω F'' c) = 1 := by
    intro c
    rw [valuation_eq_one_iff_mem_and_inv_mem₅, valuation_eq_one_iff_mem_and_inv_mem₅, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    have hf : f.toRingHom (t - algebraMap Ω F' c) = f t - algebraMap Ω F'' c := by simp
    have hi : f.toRingHom (t - algebraMap Ω F' c)⁻¹ = (f t - algebraMap Ω F'' c)⁻¹ := by rw [map_inv₀, hf]
    rw [hf, hi]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨fun h => h0 (by rw [← hf] at h; exact (map_eq_zero f.toRingHom).1 h), h1, h2⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨fun h => h0 (by rw [← hf, h, map_zero]), h1, h2⟩
  simp only [e1]
  exact and_congr Iff.rfl (forall_congr' fun c => imp_congr Iff.rfl (e2 c).symm)

end PadicSections.G.LocalCurveModels
