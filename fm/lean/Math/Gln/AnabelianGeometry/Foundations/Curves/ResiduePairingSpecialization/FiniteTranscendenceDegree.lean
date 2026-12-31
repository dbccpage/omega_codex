import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.AlgebraicValues
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnPlaces

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem lift_apply_eq_self_of_rational {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} (hC : C.IsCurveModel)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (g : C.F) (hg : g ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    (C.lift σ).σ g = g := by
  have h7 := hC.2.2.2.2.2.2.1 σ
  unfold Cv.FunctionSubfieldOver at hg
  induction hg using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact h7.2 x hx
    · rw [h7.1 a, hσ a ha]
  | one => exact map_one _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | neg x _ hx => rw [map_neg, hx]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

def SupportValuesControlledFiniteTrdeg : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (E : IntermediateField K Ω), k0 K k Ω ≤ E → Algebra.trdeg K E < Cardinal.aleph0 →
  ∀ Y : C.Dv, Y ∈ RationallySpannedDivisors C E →
  ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), (∀ x ∈ Y.support, g ∈ x.1) →
    ∃ S : Finset Ω, (∀ a ∈ S, a ∈ E) ∧
      ∀ w : ValuationSubring Ω, ((∀ x ∈ Y.support, C.vl x g ∈ w) ↔ ∀ a ∈ S, a ∈ w)

theorem supportValuesControlledFiniteTrdeg_holds : SupportValuesControlledFiniteTrdeg := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC E hkE hE Y hY g hgL hreg
  have hgE : g ∈ C.FunctionSubfieldOver E := functionsOver_mono_field hkE hgL
  obtain ⟨S, hSE, hSw⟩ := exists_finset_integral_iff_of_galoisStable Products₂.c0 hp hU E (Y.support.image (fun x => C.vl x g))
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact isAlgebraic_value_of_mem_support hp hU C hC E hkE hE Y hY x hx g hgE (hreg x hx))
    (fun σ hσ a ha => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      have hl1 := (hC.2.2.2.2.2.2.1 σ).1
      have hfix := lift_apply_eq_self_of_rational hC σ (fun c hc => hσ c (hkE hc)) g hgL
      rw [← GaloisLiftValuation.vl_gp_eq_of_lift_fixed C σ hl1 x hfix]
      refine Finset.mem_image_of_mem _ ?_
      rw [Finsupp.mem_support_iff]
      have e := GaloisActionOnPlaces₃.galoisDivisor_apply C hC σ Y x
      rw [DivisorDegreeGaloisFixed.galoisConj_eq_self_of_mem_gl hp hU hC σ hσ hY] at e
      rw [e]
      exact Finsupp.mem_support_iff.1 hx)
  refine ⟨S, hSE, fun w => ?_⟩
  rw [← hSw w]
  constructor
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact h x hx
  · intro h x hx
    exact h _ (Finset.mem_image_of_mem _ hx)

end PadicSections.G.Mv
