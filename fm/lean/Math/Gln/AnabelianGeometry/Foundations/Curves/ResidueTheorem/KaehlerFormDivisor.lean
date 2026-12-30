import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem valuation_uniformizer_zpow_le_iff₂ {C : Cv K Ω} {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1

theorem valuation_uniformizer_eq₂ {C : Cv K Ω} {V : C.CurvePlace₂} {t t' : C.F} (ht : B.IsUnif V t)
    (ht' : B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem valuation_kaehlerForm_value {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (Kc : C.Dv)
    (ω : KaehlerDifferential Ω C.F) (hF : ∀ E : C.Dv, PadicSections.O.FormIn E ω ↔ -Kc ≤ E)
    (V : C.CurvePlace₂) (τ : C.F) (hτ : B.IsUnif V τ) :
    ∃ m : ℤ, V.1.valuation (Δ.dr.liftKaehlerDifferential ω) = V.1.valuation τ ^ m ∧
      m = Kc V - Δ.K₀ V := by
  set φ := Δ.dr.liftKaehlerDifferential
  have hφ : ∀ (h x : C.F), φ (h • PadicSections.O.dd x) = h * Δ.dr x := by
    intro h x; rw [map_smul, smul_eq_mul]; congr 1
    exact Derivation.liftKaehlerDifferential_comp_D Δ.dr x
  have hvt := B.Voc_unif_ne_zero V hτ
  obtain ⟨h, hω, hh⟩ := (hF (-Kc)).2 le_rfl V τ hτ
  have hdr := derivation_uniformizer_ne_zero₂ Δ hτ
  have hω0 : φ ω = h * Δ.dr τ := by rw [hω, hφ]
  have hv1 : V.1.valuation (φ ω) = V.1.valuation h * V.1.valuation τ ^ (-Δ.K₀ V) := by
    rw [hω0, map_mul, Δ.hK V τ hτ]
  by_cases hg0 : φ ω = 0
  · exfalso
    have h0 : h = 0 := by
      rw [hω0] at hg0; exact (mul_eq_zero.1 hg0).resolve_right hdr
    have hall : PadicSections.O.FormIn (-Kc - Finsupp.single V 1) ω := by
      intro V' t' ht'
      exact ⟨0, by rw [hω, h0, zero_smul, zero_smul], by rw [map_zero]; exact zero_le⟩
    have := (hF _).1 hall V
    simp at this
  obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hg0
  refine ⟨D V, hD V τ hτ, ?_⟩
  have hup : V.1.valuation (φ ω) ≤ V.1.valuation τ ^ (Kc V - Δ.K₀ V) := by
    rw [hv1, sub_eq_add_neg, zpow_add₀ hvt]
    refine mul_le_mul_left ?_ _
    simpa using hh
  rw [hD V τ hτ, valuation_uniformizer_zpow_le_iff₂ hτ] at hup
  have hnot : ¬ PadicSections.O.FormIn (-Kc - Finsupp.single V 1) ω := by
    rw [hF]; intro hle
    have := hle V; simp at this
  unfold PadicSections.O.FormIn at hnot
  push Not at hnot
  obtain ⟨V', t', ht', hno⟩ := hnot
  by_cases hVV : V' = V
  · subst hVV
    obtain ⟨h', hω', hh'⟩ := (hF (-Kc)).2 le_rfl V' t' ht'
    have hlt := hno h' hω'
    have hdr' := derivation_uniformizer_ne_zero₂ Δ ht'
    have hg' : φ ω = h' * Δ.dr t' := by rw [hω', hφ]
    have hvt' := B.Voc_unif_ne_zero V' ht'
    have hv2 : V'.1.valuation h' = V'.1.valuation (φ ω) * V'.1.valuation t' ^ (Δ.K₀ V') := by
      rw [hg', map_mul, Δ.hK V' t' ht', mul_assoc, ← zpow_add₀ hvt', neg_add_cancel, zpow_zero,
        mul_one]
    rw [hv2, hD V' t' ht', ← zpow_add₀ hvt'] at hlt
    simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same, neg_sub] at hlt
    rw [zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hvt') ht'.1] at hlt
    omega
  · exfalso
    obtain ⟨h', hω', hh'⟩ := (hF (-Kc)).2 le_rfl V' t' ht'
    have := hno h' hω'
    simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hVV, sub_zero] at this
    exact absurd hh' (not_le.2 this)

end

end PadicSections.G.Mv
