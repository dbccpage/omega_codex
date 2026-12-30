import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion

namespace PadicSections
namespace O

open PadicSections.B

theorem DSer_der {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (V : HPlace k F) (t : F) (ht : IsUnif V t) :
    ∃ φ : F →ₐ[k] LaurentSeries k, PadicSections.V.IsLaurentExpansionAt V t φ ∧ KaehlerDifferential.D k F t ≠ 0 ∧
      ∃ δ : Derivation k F F, (∀ f : F, KaehlerDifferential.D k F f =
        δ f • KaehlerDifferential.D k F t) ∧
        ∀ (f : F) (n : ℤ), (φ (δ f)).coeff n = ((n + 1 : ℤ) : k) * (φ f).coeff (n + 1) := by
  obtain ⟨φ, hφ⟩ := PadicSections.V.laurentExpansion_at_places k F hF V t ht
  have hΩ : Module.finrank F (KaehlerDifferential k F) = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.2
  have hdt : KaehlerDifferential.D k F t ≠ 0 := by
    intro h0
    have hz : ∀ h : F, KaehlerDifferential.D k F h = 0 := fun h => by
      obtain ⟨u, hu, -⟩ := PadicSections.V.laurentExpansion_auxiliary_holds k F hF V t φ hφ h
      rw [show KaehlerDifferential.D k F h = dd (k := k) h from rfl, hu,
        show dd (k := k) t = KaehlerDifferential.D k F t from rfl, h0, smul_zero]
    have htop : (⊤ : Submodule F (KaehlerDifferential k F)) = ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation]
      apply Submodule.span_eq_bot.mpr
      rintro _ ⟨h, rfl⟩
      exact hz h
    have h1 := hΩ
    rw [← finrank_top F (KaehlerDifferential k F), htop, finrank_bot] at h1
    exact zero_ne_one h1
  have : Module.Finite F (KaehlerDifferential k F) :=
    Module.finite_of_finrank_pos (by rw [hΩ]; exact one_pos)
  let b := Module.finBasisOfFinrankEq F (KaehlerDifferential k F) hΩ
  let L := b.coord 0
  have hrep : ∀ w, w = L w • b 0 := fun w => by
    conv_lhs => rw [← b.sum_repr w]
    rw [Fin.sum_univ_one]
    rfl
  set c0 := L (KaehlerDifferential.D k F t) with hc0
  have hyp375 : c0 ≠ 0 := by
    intro h0
    apply hdt
    rw [hrep (KaehlerDifferential.D k F t), ← hc0, h0, zero_smul]
  let δ : Derivation k F F := (c0⁻¹ • L).compDer (KaehlerDifferential.D k F)
  have hδ : ∀ f : F, δ f = c0⁻¹ * L (KaehlerDifferential.D k F f) := fun f => rfl
  have hD : ∀ f : F, KaehlerDifferential.D k F f = δ f • KaehlerDifferential.D k F t := by
    intro f
    rw [hδ, hrep (KaehlerDifferential.D k F t), ← hc0, smul_smul]
    rw [mul_comm c0⁻¹, mul_assoc, inv_mul_cancel₀ hyp375, mul_one]
    exact hrep _
  refine ⟨φ, hφ, hdt, δ, hD, fun f n => ?_⟩
  obtain ⟨u, hu, hc⟩ := PadicSections.V.laurentExpansion_auxiliary_holds k F hF V t φ hφ f
  have hu' : u = δ f := by
    apply smul_left_injective F hdt
    show u • KaehlerDifferential.D k F t = δ f • KaehlerDifferential.D k F t
    rw [← hD]
    exact hu.symm
  rw [← hu']
  exact hc n

end O
end PadicSections
