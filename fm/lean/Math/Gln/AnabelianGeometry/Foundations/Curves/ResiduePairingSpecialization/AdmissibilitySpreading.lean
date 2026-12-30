import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.RationalPrincipalDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsVanishingRationalFunction : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T W : Finset C.CurvePlace₂), (∀ V ∈ T, C.IsRationalPointOver (k0 K k Ω) V) → (∀ V ∈ W, V ∉ T) →
    ∃ t ∈ C.FunctionSubfieldOver (k0 K k Ω), t ≠ 0 ∧ (∀ V ∈ T, V.1.valuation t < 1) ∧ ∀ V ∈ W, t⁻¹ ∈ V.1

def SupportValuesFinitelyControlled : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (E : IntermediateField K Ω), k0 K k Ω ≤ E → ∀ Y : C.Dv, Y ∈ RationallySpannedDivisors C E →
  ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), (∀ x ∈ Y.support, g ∈ x.1) →
    ∃ S : Finset Ω, (∀ a ∈ S, a ∈ E) ∧
      ∀ w : ValuationSubring Ω, ((∀ x ∈ Y.support, C.vl x g ∈ w) ↔ ∀ a ∈ S, a ∈ w)

theorem admissibilitySpreads_of_supportValuesControlled (hRR : ExistsVanishingRationalFunction) (hSym : SupportValuesFinitelyControlled) : AdmissibilitySpreads := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC E hE Y hY T hT s₀ u₀ rd₀ rp₀ hs₀ hR₀ hY₀
  have hfix := reduction_place_eq_self_of_rational gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hC
  obtain ⟨t, htL, ht0, htT, htW⟩ := hRR p K k Ω hp hU C hC T (Y.support.image rp₀) hT
    (fun V hV => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
      exact hY₀ x hx)
  have hgL : t⁻¹ ∈ C.FunctionSubfieldOver (k0 K k Ω) := inv_mem htL
  have hreg₀ : ∀ x ∈ Y.support, t⁻¹ ∈ x.1 ∧ C.vl x t⁻¹ ∈ s₀.w := fun x hx =>
    hR₀.2.2.2.2.2.1 x t⁻¹ hgL (htW _ (Finset.mem_image_of_mem rp₀ hx))
  obtain ⟨S, hSE, hSw⟩ := hSym p K k Ω hp hU C hC E hE Y hY t⁻¹ hgL (fun x hx => (hreg₀ x hx).1)
  refine ⟨S, fun a ha => ⟨hSE a ha, (hSw s₀.w).1 (fun x hx => (hreg₀ x hx).2) a ha⟩, ?_⟩
  intro s u rd rp hs hR hSs x hx hxT
  by_cases hxk : C.IsRationalPointOver (k0 K k Ω) x
  · rw [hfix s u rd rp hs hR x hxk] at hxT
    apply hY₀ x hx
    rwa [hfix s₀ u₀ rd₀ rp₀ hs₀ hR₀ x hxk]
  · have hGp : C.IsGenericPointOver (k0 K k Ω) x :=
      ((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 x).1.2 (regularAtNonrationalPlaces_holds p K k Ω hp hU C hC x hxk)
    have hpole : t⁻¹ ∉ (rp x).1 := by
      intro hm
      have h1 := (ValuationSubring.valuation_le_one_iff _ _).2 hm
      rw [map_inv₀] at h1
      have h2 := htT _ hxT
      have h3 : (rp x).1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
      have h4 : 1 < ((rp x).1.valuation t)⁻¹ := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h3, h2⟩
      exact absurd h1 (not_le.2 h4)
    exact value_not_integral_of_pole_at_reduction hp hU hC x hGp s u rd rp hR (rp x) rfl t⁻¹ hgL hpole
      ((hSw s.w).2 hSs x hx)

end PadicSections.G.Mv
