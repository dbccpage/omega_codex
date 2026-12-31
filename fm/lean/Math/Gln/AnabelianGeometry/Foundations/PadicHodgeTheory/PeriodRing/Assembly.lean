import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.TwistStatements
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B3_of_parts (he : B3e) (hc : B3c) : B3 := by
  intro l _ B _ O sh k ϖ q R _ D te θ t X u hB ht hX hu
  exact ⟨he l B O sh k ϖ q R D te θ t X u hB ht hX hu, hc l B O sh k ϖ q R D te θ t X u hB ht hX hu⟩

theorem B4_of_parts (h1 : B1) (h2 : B2) (h3 : B3) (hs : B4s) (hq : B4q) : B4 := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB
  obtain ⟨⟨t, ht⟩, hsur⟩ := hs l B O sh k ϖ q R D te θ hB
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  set X : R := D.al ϖ⁻¹ * (D.al ϖ - te t) with hXdef
  have hX : D.al ϖ * X = D.al ϖ - te t := by
    rw [hXdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hϖ, map_one, one_mul]
  have H1 := h1 l B O sh k ϖ q R D te θ hB
  have H2 := h2 l B O sh k ϖ q R D te θ t X hB ht hX
  have hθX : θ X = 0 := by
    have e := congrArg θ hX
    rw [map_mul, map_sub, hB.2.1, (hB.1 t).2, ht, sub_self] at e
    have : (ϖ : ℂ_[l]) ≠ 0 := by exact_mod_cast hϖ
    exact (mul_eq_zero.mp e).resolve_left this
  have hdv : ∀ σ, IsIsometryFixingField k σ → X ∣ D.ac σ X := fun σ hσ =>
    ((H2.1 _).2.1).mp (by rw [((H1.2.2 σ hσ).2 X).1, hθX, map_zero])
  let u : Au l → R := fun σ => if h : IsIsometryFixingField k σ then (hdv σ h).choose else 1
  have hu : ∀ σ, IsIsometryFixingField k σ → D.ac σ X = u σ * X := by
    intro σ hσ
    simp only [u, dif_pos hσ]
    rw [mul_comm]; exact (hdv σ hσ).choose_spec
  refine ⟨X, u, ⟨⟨hB.2.1, hsur, fun y => ⟨hB.2.2 y, H1.2.1 y, (H2.1 y).1, (H2.1 y).2.1⟩⟩,
    fun σ hσ => ⟨hu σ hσ, (H1.2.2 σ hσ).2⟩, h3 l B O sh k ϖ q R D te θ t X u hB ht hX hu,
    hq l B O sh k ϖ q R D te θ t X hB ht hX⟩⟩
end PadicSections.G.HilbertFormsHodgeTate
