import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UnramifiedCompositum.IntermediateFieldPreimage

noncomputable section

namespace PadicSections
namespace G
namespace TameExtensionGenerators

theorem semi {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L'] [Algebra K L]
    [Algebra K' L'] (ψk : K ≃+* K') (e : L ≃+* L')
    (h : ∀ k, e (algebraMap K L k) = algebraMap K' L' (ψk k)) :
    (FiniteDimensional K L → FiniteDimensional K' L') ∧
    Module.finrank K L = Module.finrank K' L' ∧ (IsGalois K L → IsGalois K' L') ∧
    Nonempty ((L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L')) := by
  letI : Algebra K K' := ψk.toRingHom.toAlgebra
  letI : Algebra K L' := ((algebraMap K' L').comp ψk.toRingHom).toAlgebra
  haveI : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e' : L ≃ₐ[K] L' := AlgEquiv.ofRingEquiv (f := e) h
  let ψa : K ≃ₐ[K] K' := AlgEquiv.ofRingEquiv (f := ψk) (fun _ => rfl)
  have hKK : Module.finrank K K' = 1 := ψa.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K)
  have hsurj : ∀ k' : K', ∃ k : K, algebraMap K K' k = k' := fun k' => ⟨ψk.symm k', by simp [RingHom.algebraMap_toAlgebra]⟩
  refine ⟨fun hf => ?_, ?_, fun hg => ?_, ?_⟩
  · haveI := hf
    haveI : FiniteDimensional K L' := Module.Finite.equiv e'.toLinearEquiv
    exact Module.Finite.of_restrictScalars_finite K K' L'
  · rw [e'.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank K K' L', hKK, one_mul]
  · haveI := hg
    haveI : IsGalois K L' := IsGalois.of_algEquiv e'
    exact IsGalois.tower_top_of_isGalois K K' L'
  · refine ⟨(AlgEquiv.autCongr e').trans ?_⟩
    exact
      { toFun := fun σ => AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun k' => by
          obtain ⟨k, rfl⟩ := hsurj k'
          rw [← IsScalarTower.algebraMap_apply]
          exact σ.commutes k)
        invFun := fun τ => τ.restrictScalars K
        left_inv := fun σ => by ext; rfl
        right_inv := fun τ => by ext; rfl
        map_mul' := fun σ τ => by ext; rfl }


open IntermediateFieldPreimage

variable {F F' : Type} [Field F] [Field F']

def gen (p : ℕ) (P : ValuationSubring (HE.Cl (RatFunc F)) → Prop) :
    IntermediateField (RatFunc F) (HE.Cl (RatFunc F)) :=
  ⨆ E : {E : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F)) //
      FiniteDimensional (HE.kz (F := F) p) E ∧ IsGalois (HE.kz (F := F) p) E ∧
      Group.IsSolvable (E ≃ₐ[HE.kz (F := F) p] E) ∧
      Nat.Coprime (Module.finrank (HE.kz (F := F) p) E) p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → P w →
        ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kz (F := F) p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E.1, g x = x},
    E.1.restrictScalars (RatFunc F)

theorem MV_eq_gen (p : ℕ) (c : F) : HE.MaximalSolvablePrimeToPExtension₂ p c = gen p (HE.OffFour c) := rfl

theorem maximalSolvableTameExtension_eq_gen (p : ℕ) (T : Set (HE.Cl (RatFunc F))) :
    MaximalSolvablePrimeToPExtension p T = gen p (fun w => ∀ t ∈ T, ¬ w.valuation t < 1) := rfl

theorem kz_le_generated (p : ℕ) (P : ValuationSubring (HE.Cl (RatFunc F)) → Prop) :
    ∀ x ∈ HE.kz (F := F) p, x ∈ gen p P := by
  intro x hx
  let B : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F)) := ⊥
  have hfix : ∀ (σ : B ≃ₐ[HE.kz (F := F) p] B) (y : B), σ y = y := by
    intro σ y
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 y.2
    have : y = algebraMap (HE.kz (F := F) p) B k := Subtype.ext hk.symm
    rw [this, σ.commutes]
  have hB : FiniteDimensional (HE.kz (F := F) p) B ∧ IsGalois (HE.kz (F := F) p) B ∧
      Group.IsSolvable (B ≃ₐ[HE.kz (F := F) p] B) ∧
      Nat.Coprime (Module.finrank (HE.kz (F := F) p) B) p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → P w →
        ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kz (F := F) p, g x = x) → HE.InertAt g w →
          ∀ x ∈ B, g x = x := by
    refine ⟨inferInstance, inferInstance, isSolvable_of_comm fun a b => ?_, ?_, ?_⟩
    · ext y; simp [hfix]
    · rw [IntermediateField.finrank_bot]; exact Nat.coprime_one_left p
    · intro w _ _ g hg _ y hy
      obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact hg _ k.2
  have hxB : x ∈ B := IntermediateField.mem_bot.2 ⟨⟨x, hx⟩, rfl⟩
  exact (le_iSup (fun E : {E : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F)) //
      FiniteDimensional (HE.kz (F := F) p) E ∧ IsGalois (HE.kz (F := F) p) E ∧
      Group.IsSolvable (E ≃ₐ[HE.kz (F := F) p] E) ∧
      Nat.Coprime (Module.finrank (HE.kz (F := F) p) E) p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → P w →
        ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kz (F := F) p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E.1, g x = x} => E.1.restrictScalars (RatFunc F)) ⟨B, hB⟩) hxB

end TameExtensionGenerators
end G
end PadicSections
