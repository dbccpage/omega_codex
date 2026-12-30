import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.InertiaConjugation

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE

theorem inertiaStable_mv {p : ℕ} {F : Type} [Field F] (c : F) (g : GK (RatFunc F))
    (hg : ∀ x ∈ kSet (K := RatFunc F) p, g x = x) : ∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, g x ∈ MaximalSolvablePrimeToPExtension₂ p c := by
  have hk := fixes_kz_of_fixes_constants g hg
  let gk : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F) :=
    AlgEquiv.ofRingEquiv (f := g.toRingEquiv) (fun x => hk x.1 x.2)
  have hgk : ∀ y, gk y = g y := fun _ => rfl
  suffices h : MaximalSolvablePrimeToPExtension₂ p c ≤ (MaximalSolvablePrimeToPExtension₂ p c).comap (g : Cl (RatFunc F) →ₐ[RatFunc F] Cl (RatFunc F)) from
    fun x hx => h hx
  refine iSup_le fun E => ?_
  intro y hy
  show g y ∈ MaximalSolvablePrimeToPExtension₂ p c
  obtain ⟨E, hfin, hgal, hsol, hdeg, hin⟩ := E
  haveI := hfin
  haveI := hgal
  haveI := hsol
  let E' := E.map (gk : Cl (RatFunc F) →ₐ[kz (F := F) p] Cl (RatFunc F))
  let e : E ≃ₐ[kz (F := F) p] E' := E.equivMap _
  have h1 : FiniteDimensional (kz (F := F) p) E' := inferInstance
  have h2 : IsGalois (kz (F := F) p) E' := IsGalois.of_algEquiv e
  have h3 := Group.isSolvable_of_surjective (f := (AlgEquiv.autCongr e).toMonoidHom)
    (AlgEquiv.autCongr e).surjective
  have h4 : Nat.Coprime (Module.finrank (kz (F := F) p) E') p := by
    rw [← e.toLinearEquiv.finrank_eq]; exact hdeg
  have h5 : ∀ w : ValuationSubring (Cl (RatFunc F)), w ≠ ⊤ → OffFour c w →
      ∀ h : GK (RatFunc F), (∀ x ∈ kz (F := F) p, h x = x) → InertAt h w → ∀ x ∈ E', h x = x := by
    intro w hw hoff h hh hI x hx
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map E).1 hx
    have hfix : ∀ x ∈ kz (F := F) p, (g⁻¹ * h * g) x = x := by
      intro x hx
      simp only [AlgEquiv.mul_apply]
      rw [hk x hx, hh x hx]
      show g.symm x = x
      conv_lhs => rw [← hk x hx]
      exact g.symm_apply_apply x
    have hw' : w.comap (g : Cl (RatFunc F) →+* Cl (RatFunc F)) ≠ ⊤ := by
      intro hc
      apply hw
      ext a
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have : g.symm a ∈ w.comap (g : Cl (RatFunc F) →+* Cl (RatFunc F)) := by rw [hc]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this
    have := hin (w.comap (g : Cl (RatFunc F) →+* Cl (RatFunc F))) hw' (offFour_comap_galois c g w hoff)
      (g⁻¹ * h * g) hfix (inertAt_conj_comap g h w hI) y hy
    simp only [AlgEquiv.mul_apply] at this
    have := congrArg g this
    rw [show g⁻¹ = g.symm from rfl, g.apply_symm_apply] at this
    exact this
  have key : E'.restrictScalars (RatFunc F) ≤ MaximalSolvablePrimeToPExtension₂ p c := by
    unfold MaximalSolvablePrimeToPExtension₂
    exact le_iSup_of_le ⟨E', h1, h2, h3, h4, h5⟩ le_rfl
  exact key ((IntermediateField.mem_map E).2 ⟨y, hy, rfl⟩)

end LFunctionModPrime
end G
end PadicSections
