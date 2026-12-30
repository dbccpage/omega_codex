import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.FormCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_divisors_valuation_and_differential [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {V₀ : HPlace k F} {t : F} (ht : IsUnif V₀ t) :
    ∃ Dt K : HDiv k F, (∀ (w : HPlace k F) (π : F), IsUnif w π → w.1.valuation t = w.1.valuation π ^ (Dt w)) ∧
      (∀ (w : HPlace k F) (π μ : F), IsUnif w π → dd (k := k) t = μ • dd (k := k) π →
        w.1.valuation μ = w.1.valuation π ^ (K w)) ∧
      (∀ (w : HPlace k F) (π : F), IsUnif w π → ∃ μ : F, dd (k := k) t = μ • dd (k := k) π) := by
  have ht0 : t ≠ 0 := VDetLoc_unif_ne ht
  have hdt := dUniformizerNeZero_univ_zero p k F hp hF V₀ t ht
  obtain ⟨Dt, hDt⟩ := (PadicSections.V.CBaseT_base k F hF).2.2.1 t ht0
  obtain ⟨K, hK⟩ := PadicSections.V.exists_form_divisor k F hF (dd (k := k) t) hdt
  refine ⟨Dt, K, fun w π hπ => hDt w π hπ, fun w π μ hπ hμ => ?_, fun w π hπ => ?_⟩
  · exact VDetLoc_formOrd hp hF (dd (k := k) t) K hK w π hπ μ hμ
  · exact formsSpannedByDUniformizer_univ_zero p k F hp hF w π hπ (dd (k := k) t)

theorem VDetLoc_coefs [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {V₀ : HPlace k F} {t : F} (ht : IsUnif V₀ t) (ω : KaehlerDifferential k F) :
    ∃ a : Fin p → F, ω = (∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) • dd (k := k) t := by
  obtain ⟨h, hh⟩ := formsSpannedByDUniformizer_univ_zero p k F hp hF V₀ t ht ω
  obtain ⟨a, ha⟩ := PadicSections.K.frobenius_uniformizerPowersSpan_holds p k F hp hF V₀ t ht h
  exact ⟨a, by rw [hh, ha]⟩

theorem VDetLoc_top_zero [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C)
    {V₀ : HPlace k F} {t : F} (ht : IsUnif V₀ t) (ω : KaehlerDifferential k F) (hCω : C ω = 0)
    (a : Fin p → F) (ha : ω = (∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) • dd (k := k) t) :
    ∀ j : Fin p, (j : ℕ) = p - 1 → a j = 0 := by
  intro j hj
  have hdt := dUniformizerNeZero_univ_zero p k F hp hF V₀ t ht
  have h1 := cartier_pow_smul_pthPower_expansion hp hC t a j
  rw [← ha, hj, Nat.sub_self, pow_zero, one_smul, hCω] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right hdt

end G
end PadicSections
