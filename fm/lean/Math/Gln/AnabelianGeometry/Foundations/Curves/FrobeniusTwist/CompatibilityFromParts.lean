import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors

noncomputable section

open Classical

namespace PadicSections.G.CompatibilityFromParts

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UnderlyingPlaceValue PadicSections.G.TwistPowerIsomorphism PadicSections.G.PlaceComapUniformizer

theorem frobenius_twist_compatibility_of_parts (hE : FrobeniusTwistExistence) (hX : CurveMapOnPlacesParts.Fix) (hU : CurveMapOnPlacesParts.PlaceBelowExists) : TwistedCurveStatement := by
  intro p k Ω _ _ _ hp hUm C' Cm' C₁ hC' hCm' hC₁ G _ j' ρ' hCov i j₁ hT₁
  obtain ⟨⟨C₂, j₂, hC₂, hT₂⟩, -⟩ := hE p k Ω hp hUm C' hC' i
  have hC₂0 : C₂.IsCurveModel := hC₂.1
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hUm.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  have : CharP C₂.F p := charP_of_injective_algebraMap (algebraMap k C₂.F).injective p
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  obtain ⟨hmp, hun, hinj, hau, hfix⟩ := hCov
  let j₃ : C₂.F →ₐ[Ω] C₁.F :=
    { toRingHom := (Φ hT₁).symm.toRingHom.comp ((j' : C'.F →+* Cm'.F).comp (Φ hT₂).toRingHom)
      commutes' := fun a => by
        show (Φ hT₁).symm (j' (Φ hT₂ (algebraMap Ω C₂.F a))) = algebraMap Ω C₁.F a
        rw [Φ_alg, AlgHom.commutes, RingEquiv.symm_apply_eq, Φ_alg] }
  have hj₃ : ∀ x, j₃ x = (Φ hT₁).symm (j' (Φ hT₂ x)) := fun _ => rfl
  let r : G → (C₁.F ≃ₐ[Ω] C₁.F) := fun g =>
    AlgEquiv.ofRingEquiv (f := (Φ hT₁).trans ((ρ' g).toRingEquiv.trans (Φ hT₁).symm)) (fun a => by
      show (Φ hT₁).symm (ρ' g (Φ hT₁ (algebraMap Ω C₁.F a))) = algebraMap Ω C₁.F a
      rw [Φ_alg, AlgEquiv.commutes, RingEquiv.symm_apply_eq, Φ_alg])
  have hr : ∀ g x, r g x = (Φ hT₁).symm (ρ' g (Φ hT₁ x)) := fun _ _ => rfl
  let ρ₁ : G →* (C₁.F ≃ₐ[Ω] C₁.F) :=
    { toFun := r
      map_one' := by ext x; rw [hr, map_one]; simp
      map_mul' := fun g h => by ext x; rw [hr, map_mul]; simp [hr] }
  have hρ₁ : ∀ g x, ρ₁ g x = (Φ hT₁).symm (ρ' g (Φ hT₁ x)) := fun _ _ => rfl
  refine ⟨C₂, j₂, j₃, ρ₁, hC₂0, hT₂, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ hσ f
    rw [hj₃, hj₃, Φ_lift hT₂ σ hσ, hmp σ hσ, RingEquiv.symm_apply_eq, Φ_lift hT₁ σ hσ,
      RingEquiv.apply_symm_apply]
  · intro W τ hτ
    have e1 := placeBelow_val_eq_comap hU hC₂0 hC₁ j₃ W
    have e2 := placeBelow_val_eq_comap hU hC' hCm' j' (frobeniusTwistPlaceBelow hΩ hT₁ W)
    have h1 : (und j₃ W).1 = (und j' (frobeniusTwistPlaceBelow hΩ hT₁ W)).1.comap (Φ hT₂).toRingHom := by
      rw [e1, e2]; ext x; simp only [ValuationSubring.mem_comap, plc_val_eq_comap]; rfl
    have h2 := unif_iso (Φ hT₂) _ _ h1 hτ
    have h3 := hun (frobeniusTwistPlaceBelow hΩ hT₁ W) _ h2
    exact unif_iso (Φ hT₁).symm (frobeniusTwistPlaceBelow hΩ hT₁ W) W (plc_val_eq_comap hΩ hT₁ W) h3
  · intro g h hgh
    apply hinj
    ext x
    have h1 : (Φ hT₁).symm (ρ' g x) = (Φ hT₁).symm (ρ' h x) := by
      have := congrArg (fun φ : C₁.F ≃ₐ[Ω] C₁.F => φ ((Φ hT₁).symm x)) hgh
      simpa [hρ₁] using this
    exact (Φ hT₁).symm.injective h1
  · intro g
    show ∀ f, f ∈ C₁.FunctionSubfieldOver (k0 k k Ω) ↔ ρ₁ g f ∈ C₁.FunctionSubfieldOver (k0 k k Ω)
    intro f
    rw [mem_functionsOver_iff_powerIso_mem hX hp hUm hCm' hC₁ hT₁ f, mem_functionsOver_iff_powerIso_mem hX hp hUm hCm' hC₁ hT₁ (ρ₁ g f), hρ₁,
      RingEquiv.apply_symm_apply]
    exact (hau g) (Φ hT₁ f)
  · intro x
    have hx : x ∈ j₃.range ↔ Φ hT₁ x ∈ j'.range := by
      rw [AlgHom.mem_range, AlgHom.mem_range]
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨Φ hT₂ f, by rw [hj₃, RingEquiv.apply_symm_apply]⟩
      · rintro ⟨y, hy⟩
        refine ⟨(Φ hT₂).symm y, ?_⟩
        rw [hj₃, RingEquiv.apply_symm_apply, hy, RingEquiv.symm_apply_apply]
    rw [hx, hfix]
    refine forall_congr' (fun g => ?_)
    rw [hρ₁, RingEquiv.symm_apply_eq]
  · intro g x
    rw [hρ₁, Φ_J, map_pow, Φ_symm_pow]

end PadicSections.G.CompatibilityFromParts
