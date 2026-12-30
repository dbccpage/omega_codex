import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.FiniteOrbit
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.B GaloisActionLift FiniteOrbitMembership

theorem rationalPlaceClosedFieldCriterion_of (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPv : PlaceDivisorSecondStatement) : GaloisActionFirstClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L V hCl
  have hfix := ((c0_of p K k Ω hp hU).2.1 L hCl).2
  have hAcC := hAc p K k Ω hp hU C hC
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have key : ∀ σ : Ω ≃ₐ[K] Ω, ∀ f ∈ C.F₀, f ∈ V.1 →
      f ∈ (C.gp σ V).1 ∧ C.vl (C.gp σ V) f = σ (C.vl V f) := by
    intro σ f hf0 hfV
    obtain ⟨t₀, -, -, ht⟩ := (hGn p K k Ω hp hU C hC).1 V
    set u := t₀ - algebraMap Ω C.F (C.vl V t₀)
    have hmem : f ∈ (C.gp σ V).1 := by
      change (C.lift σ).σ.symm f ∈ V.1
      rw [lift_symm_F0 C hC σ hf0]; exact hfV
    have hu' := (hAcC.2.2 σ).2.1 V u 0 f ht
    refine ⟨hmem, ?_⟩
    calc C.vl (C.gp σ V) f = C.cf (C.gp σ V) ((C.lift σ).σ u) 0 ((C.lift σ).σ f) := by
          rw [lift_F0 C hC σ hf0]; exact (hcf _ _ hu'.1).2.2.2 f hmem
      _ = σ (C.cf V u 0 f) := hu'.2
      _ = σ (C.vl V f) := by rw [(hcf V u ht).2.2.2 f hfV]
  have hA : (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V = V) ↔ C.IsRationalPointOver L V := by
    refine ⟨fun h => (hPv p K k Ω hp hU C hC L V).2 (fun f hf0 hfV => hfix _ (fun σ hσ => ?_)),
      fun hPt σ hσ => (hAcC.2.2 σ).2.2 L V hPt hσ⟩
    have := (key σ f hf0 hfV).2
    rw [h σ hσ] at this
    exact this.symm
  refine ⟨hA, fun hfin => hA.2 ((hPv p K k Ω hp hU C hC L V).2 fun f hf0 hfV => ?_)⟩
  refine mem_of_finite_orbit L hCl.1 hfix _ ((hfin.image fun W => C.vl W f).subset ?_)
  rintro b ⟨τ, hτ, rfl⟩
  exact ⟨C.gp τ V, ⟨τ, hτ, rfl⟩, (key τ f hf0 hfV).2⟩

end PadicSections.G.ThetaVarieties
