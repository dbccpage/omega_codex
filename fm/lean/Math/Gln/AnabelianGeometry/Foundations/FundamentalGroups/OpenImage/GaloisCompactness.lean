import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.FiniteGaloisStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace GaloisOpenImageEqualizerField

open ConstantFixingAutomorphisms OpenImageFiniteLevel

def eqF {R : Type} [Field R] (a b : HE.GK R) : IntermediateField R (HE.Cl R) :=
  (AlgHom.equalizer a.toAlgHom b.toAlgHom).toIntermediateField (fun x hx => by
    rw [AlgHom.mem_equalizer] at hx ⊢
    have hx' : a x = b x := hx
    show a x⁻¹ = b x⁻¹
    rw [map_inv₀, map_inv₀, hx'])

theorem mem_eqF {R : Type} [Field R] (a b : HE.GK R) (x : HE.Cl R) : x ∈ eqF a b ↔ a x = b x := by
  show x ∈ AlgHom.equalizer a.toAlgHom b.toAlgHom ↔ _
  rw [AlgHom.mem_equalizer]
  rfl

theorem kz_le_of_set {p : ℕ} [Fact p.Prime] (T : Set (HE.Cl (RatFunc (ZMod p)))) :
    HE.kz (F := ZMod p) p ≤ MaximalSolvablePrimeToPExtension (F := ZMod p) p T := by
  have hsub : Subsingleton ((⊥ : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))))
      ≃ₐ[HE.kz (F := ZMod p) p] (⊥ : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))))) := by
    refine ⟨fun σ τ => AlgEquiv.ext fun y => ?_⟩
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp y.2
    have : y = algebraMap _ _ a := Subtype.ext ha.symm
    rw [this, σ.commutes, τ.commutes]
  have h := le_iSup (fun E : {E : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))) //
      FiniteDimensional (HE.kz (F := ZMod p) p) E ∧ IsGalois (HE.kz (F := ZMod p) p) E ∧
      Group.IsSolvable (E ≃ₐ[HE.kz (F := ZMod p) p] E) ∧
      Nat.Coprime (Module.finrank (HE.kz (F := ZMod p) p) E) p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc (ZMod p))), w ≠ ⊤ → (∀ t ∈ T, ¬ w.valuation t < 1) →
        ∀ g : HE.GK (RatFunc (ZMod p)), (∀ x ∈ HE.kz (F := ZMod p) p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E.1, g x = x} => E.1.restrictScalars (RatFunc (ZMod p)))
    ⟨⊥, inferInstance, inferInstance, Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _), by
      rw [IntermediateField.finrank_bot]; exact Nat.coprime_one_left p, by
      intro w _ _ g hg _ x hx
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx
      rw [← ha]; exact hg _ a.2⟩
  rw [IntermediateField.restrictScalars_bot_eq_self] at h
  exact h

end GaloisOpenImageEqualizerField
end G
end PadicSections
