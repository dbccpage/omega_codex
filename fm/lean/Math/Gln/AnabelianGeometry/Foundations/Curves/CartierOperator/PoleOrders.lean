import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.AlgebraicProperties
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.CoordinateIndependence
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.CoefficientValuation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem exists_valuation_eq_unif_zpow₂ [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F) {V : C.CurvePlace₂} {τ : C.F}
    (hτ : B.IsUnif V τ) : ∀ f : C.F, f ≠ 0 → ∃ m : ℤ, V.1.valuation f = V.1.valuation τ ^ m := by
  intro f hf
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 f hf
  exact ⟨D V, hD V τ hτ⟩

theorem derivation_uniformizer_ne_zero (Δ : CoordinateDerivation₂ C) (p : ℕ) [hp : Fact p.Prime] [IsAlgClosed Ω]
    (hF : B.IsFunField Ω C.F) (hA : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
    {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ) : Δ.dr τ ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ := (hA τ).1 h0
  have hτ0 : τ ≠ 0 := fun h => B.Voc_unif_ne_zero V hτ (by rw [h, map_zero])
  have he0 : e ≠ 0 := by rintro rfl; exact hτ0 (by rw [he, zero_pow hp.out.ne_zero])
  obtain ⟨m, hm⟩ := exists_valuation_eq_unif_zpow₂ hF hτ e he0
  have g0 := valuation_unif_pos hτ
  have hinj := (zpow_right_strictAnti₀ g0 hτ.1).injective
  have h1 : V.1.valuation τ ^ (1 : ℤ) = V.1.valuation τ ^ (m * p) := by
    conv_lhs => rw [zpow_one, he]
    rw [map_pow, hm, zpow_mul, zpow_natCast]
  have h2 := hinj h1
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  rcases le_or_gt m 0 with hm0 | hm0
  · nlinarith
  · nlinarith

theorem cartierPoleClauses_holds : CartierPoleClauses := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hD
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := hU.1
  haveI : CharP C.F p := functionField_charP C p
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have key : ∀ (D E : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D + E) → 0 ≤ E → (∀ V, E V ≤ 1) →
      Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles (D + E) := by
    intro D E h hh hE hE1
    unfold CoordinateDerivation₂.FormsWithBoundedPoles at hh ⊢
    rw [PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃] at hh ⊢
    intro V t ht
    have hdr := derivation_uniformizer_ne_zero Δ p hF hD.1 ht
    obtain ⟨b, hb, -⟩ := hD.2.1 t hdr (h / Δ.dr t)
    have hh' : h = (∑ i, b i ^ p * t ^ (i : ℕ)) * Δ.dr t := by rw [← hb]; field_simp
    have hK := Δ.hK V t ht
    have g0 := valuation_unif_pos ht
    have hv := hh V t ht
    rw [hh', map_mul, hK] at hv
    rw [hh', cartier_sum_pow_mul_deriv Δ p hD.1 hD.2.1 t hdr b, map_mul, hK]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hv ⊢
    have hγ : V.1.valuation t ≠ 0 := g0.ne'
    have hv2 : V.1.valuation (∑ i, b i ^ p * t ^ (i : ℕ)) ≤
        V.1.valuation t ^ (-((p : ℤ) * D V + E V)) := by
      have e1 : V.1.valuation t ^ (-(Δ.K₀ V + ((p : ℤ) * D V + E V))) =
          V.1.valuation t ^ (-((p : ℤ) * D V + E V)) * V.1.valuation t ^ (-Δ.K₀ V) := by
        rw [← zpow_add₀ hγ]; ring_nf
      rw [e1] at hv
      exact le_of_mul_le_mul_right hv (zpow_pos g0 _)
    have hl := valuation_last_coeff_le p ht (exists_valuation_eq_unif_zpow₂ hF ht) b (D V) (E V) (hE V) (hE1 V) hv2
    have e2 : V.1.valuation t ^ (-(Δ.K₀ V + (D V + E V))) =
        V.1.valuation t ^ (-(D V + E V)) * V.1.valuation t ^ (-Δ.K₀ V) := by
      rw [← zpow_add₀ hγ]; ring_nf
    rw [e2]
    exact mul_le_mul_left hl _
  refine ⟨fun D h hh => ?_, fun D E h hh hE hE1 => key D E h hh hE hE1⟩
  have := key D 0 h (by rwa [add_zero]) le_rfl (fun _ => by simp)
  rwa [add_zero] at this

end PadicSections.G.Mv
