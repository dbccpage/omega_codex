import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.FrobeniusIterates
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C1lE
variable {l : ℕ} [Fact l.Prime]

theorem padicComplex_norm_prime₈ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' l (l : ℚ_[l])
  rw [Padic.norm_p] at h
  simpa using h

theorem padicComplex_norm_algebraMap₂ (d : ℚ_[l]) : ‖algebraMap ℚ_[l] ℂ_[l] d‖ = ‖d‖ := PadicComplex.norm_extends' l d

theorem mem_and_norm_le_one_of_Ob (k : FinitePadicSubfield l) (c : IntegerSubring₃ k) : (c : ℂ_[l]) ∈ k.1 ∧ ‖(c : ℂ_[l])‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := c
  show c ∈ k.1 ∧ ‖c‖ ≤ 1
  induction hc using Subring.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, by simp⟩
  | one => exact ⟨one_mem _, by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y, hx.2, hy.2]⟩

theorem iterate_eq_pow_pow_of_map_eq_pow₂ {R0 : Type} [CommRing R0] (φ : R0 →+* R0) {y : R0} {a : ℕ} (h : φ y = y ^ a) (n : ℕ) :
    φ^[n] y = y ^ (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, h, ← pow_mul, pow_succ, mul_comm a]

variable {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R]

theorem frobenius_section_eq_pow (P : HeightTwoPeriodRing k ρ f R) {z : ℂ_[l]} (hz : ‖z‖ ≤ 1) : P.Φ (P.s z) = P.s z ^ l ^ (2 * f) := by
  obtain ⟨-, -, h0, h1⟩ := P.li z hz
  rw [show P.s z = ((⟨P.s z, h0⟩ : P.R₀) : R) from rfl, (P.nm.2 ⟨P.s z, h0⟩).2,
    iterate_eq_pow_pow_of_map_eq_pow₂ P.φ (Subtype.ext h1) f]
  push_cast; rw [← pow_mul]

theorem norm_al_le₂ (P : HeightTwoPeriodRing k ρ f R) (c : k.1) : ‖P.al c‖ ≤ ‖(c : ℂ_[l])‖ := by
  have h := (P.cs c).2.2.1 1
  rw [mul_one] at h
  rw [h]; exact mul_le_of_le_one_right (norm_nonneg _) P.ul.1.2.2

end C1lE
end PadicSections.G.LocalCurveModels
