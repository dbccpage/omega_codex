import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Residues.ResidueAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.Residues.DoublePoleCoefficient
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.FormsAndInvolutions

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_of_valuation_le_zpow_neg_zero {V : HPlace k F} {t f : F} (h : V.1.valuation f ≤ V.1.valuation t ^ (-(0 : ℤ))) :
    f ∈ V.1 := by
  rw [neg_zero, zpow_zero] at h
  exact (V.1.valuation_le_one_iff f).1 h

theorem mul_mem_of_valuation_le_zpow_neg_one {V : HPlace k F} {t f : F} (ht : t ≠ 0)
    (h : V.1.valuation f ≤ V.1.valuation t ^ (-(1 : ℤ))) : t * f ∈ V.1 := by
  apply (V.1.valuation_le_one_iff _).1
  have h0 : V.1.valuation t ≠ 0 := by simpa using ht
  rw [map_mul]
  calc V.1.valuation t * V.1.valuation f ≤ V.1.valuation t * V.1.valuation t ^ (-(1 : ℤ)) := by
        gcongr
    _ = 1 := by rw [zpow_neg_one, mul_inv_cancel₀ h0]

theorem ne_zero_of_laurent_expansion {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt V t φ) : t ≠ 0 := by
  intro ht
  have := hE.2.1
  rw [ht, map_zero] at this
  exact HahnSeries.single_ne_zero (one_ne_zero (α := k)) (by unfold LaurentSeriesX at this; exact this.symm)

open Classical in
theorem MResE_loc {V : HPlace k F} {r : KaehlerDifferential k F →ₗ[k] k}
    (hr : IsResidueMapAt V r) {B : HDiv k F} (hB : IsReducedEffectiveDivisor B) {u : F} (hu : InL B u) (e N : ℕ)
    {g₀ g₁ g₂ h : F} {η₂ : KaehlerDifferential k F}
    (hg0 : FormIn 0 (dd (k := k) g₀)) (hg1 : FormIn 0 (dd (k := k) g₁)) (hη : FormIn B η₂)
    (hh : FormIn 0 (dd (k := k) h))
    (heq : η₂ + ((e : F) * u) • dd (k := k) g₁ - ((N : F) * u ^ 2) • dd (k := k) g₀ =
      dd (k := k) g₂) :
    r (g₂ • dd (k := k) h) =
      if V ∈ B.support then (N : k) * (r (u • dd (k := k) g₀) * r (u • dd (k := k) h)) else 0 := by
  obtain ⟨t, φ, hE, hres⟩ := hr
  have ht := hE.1
  obtain ⟨a₀, ha0, hv0⟩ := hg0 V t ht
  obtain ⟨a₁, ha1, hv1⟩ := hg1 V t ht
  obtain ⟨ah, hah, hvh⟩ := hh V t ht
  obtain ⟨a₂, ha2, hv2⟩ := hη V t ht
  have hvu := hu V t ht
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv0 hv1 hvh
  have h0 : a₀ ∈ V.1 := (V.1.valuation_le_one_iff _).1 hv0
  have h1 : a₁ ∈ V.1 := (V.1.valuation_le_one_iff _).1 hv1
  have hhm : ah ∈ V.1 := (V.1.valuation_le_one_iff _).1 hvh
  have hβ : dd (k := k) g₂ = (a₂ + (e : k) • (u * a₁) - (N : k) • (u ^ 2 * a₀)) • dd (k := k) t := by
    rw [← heq, ha2, ha1, ha0]
    simp only [Algebra.smul_def, map_natCast]
    module
  have hsm : ∀ (z : k) (x : F), x ∈ V.1 → z • x ∈ V.1 := fun z x hx => by
    rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 z) hx
  by_cases hV : V ∈ B.support
  · have hBV : B V = 1 := by
      have := Finsupp.mem_support_iff.1 hV
      have h1' := hB.2 V
      have h0' : 0 ≤ B V := hB.1 V
      omega
    rw [hBV] at hv2 hvu
    have tne := ne_zero_of_laurent_expansion hE
    have hut := mul_mem_of_valuation_le_zpow_neg_one tne hvu
    have h2t := mul_mem_of_valuation_le_zpow_neg_one tne hv2
    obtain ⟨hb3, hb2⟩ := expansion_double_pole_coeff hE (e : k) (N : k) hut h2t h1 h0
    rw [if_pos hV, residue_smul_D_eq_coeff_mul_of_double_pole hE hres hβ hah hhm hb3 hb2, ha0, hah, smul_smul, smul_smul,
      residue_mul_smul_D_of_simple_pole hE hres hut h0, residue_mul_smul_D_of_simple_pole hE hres hut hhm]
    ring
  · have hBV : B V = 0 := Finsupp.notMem_support_iff.1 hV
    rw [hBV] at hv2 hvu
    have hu' := mem_of_valuation_le_zpow_neg_zero hvu
    have h2 := mem_of_valuation_le_zpow_neg_zero hv2
    rw [if_neg hV]
    refine residue_smul_D_eq_zero_of_regular₂ hE hres hβ hah hhm ?_
    exact sub_mem (add_mem h2 (hsm _ _ (V.1.mul_mem _ _ hu' h1)))
      (hsm _ _ (V.1.mul_mem _ _ (V.1.pow_mem hu' 2) h0))

open Classical in
theorem MResE_in {V : HPlace k F} {r : KaehlerDifferential k F →ₗ[k] k}
    (hr : IsResidueMapAt V r) {B : HDiv k F} (hB : IsReducedEffectiveDivisor B) {u : F} (hu : InL B u) (e N : ℕ)
    {g₀ g₁ g₂ h : F} {η₂ : KaehlerDifferential k F}
    (hg0 : FormIn 0 (dd (k := k) g₀)) (hg1 : FormIn 0 (dd (k := k) g₁)) (hη : FormIn B η₂)
    (hh : FormIn 0 (dd (k := k) h))
    (heq : η₂ + ((e : F) * u) • dd (k := k) g₁ - ((N : F) * u ^ 2) • dd (k := k) g₀ =
      dd (k := k) g₂) (hV : V ∈ B.support) :
    r (g₂ • dd (k := k) h) = (N : k) * (r (u • dd (k := k) g₀) * r (u • dd (k := k) h)) := by
  rw [MResE_loc hr hB hu e N hg0 hg1 hη hh heq, if_pos hV]

open Classical in
theorem MResE_out {V : HPlace k F} {r : KaehlerDifferential k F →ₗ[k] k}
    (hr : IsResidueMapAt V r) {B : HDiv k F} (hB : IsReducedEffectiveDivisor B) {u : F} (hu : InL B u) (e N : ℕ)
    {g₀ g₁ g₂ h : F} {η₂ : KaehlerDifferential k F}
    (hg0 : FormIn 0 (dd (k := k) g₀)) (hg1 : FormIn 0 (dd (k := k) g₁)) (hη : FormIn B η₂)
    (hh : FormIn 0 (dd (k := k) h))
    (heq : η₂ + ((e : F) * u) • dd (k := k) g₁ - ((N : F) * u ^ 2) • dd (k := k) g₀ =
      dd (k := k) g₂) (hV : V ∉ B.support) : r (g₂ • dd (k := k) h) = 0 := by
  rw [MResE_loc hr hB hu e N hg0 hg1 hη hh heq, if_neg hV]

end
end G
end PadicSections
