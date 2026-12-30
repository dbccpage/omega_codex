import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniUnipotent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.ProfiniteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def LiftConjPreservesCharOnJ : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ S : Set (HPlace k L), twHypS S →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (si : A ≃ₐ[L] A) (τ : RingAut (twT A F AA l (ConstantAndGenericPlaces k L A F S))), IsTowerLift io si τ →
    ∀ χ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) →* Multiplicative (ZMod l), IsOpen (χ.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) →
    ∀ j ∈ EmbeddingFixingSubgroup io, ∀ g', twIsConj τ j g' → χ g' = χ j

def LiftConjPreservesCharVanishingOnJ : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ S : Set (HPlace k L), twHypS S →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (si : A ≃ₐ[L] A) (τ : RingAut (twT A F AA l (ConstantAndGenericPlaces k L A F S))), IsTowerLift io si τ →
    ∀ χ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) →* Multiplicative (ZMod l), IsOpen (χ.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) →
    (∀ j ∈ EmbeddingFixingSubgroup io, χ j = 1) → ∀ g g', twIsConj τ g g' → χ g' = χ g

theorem frattini_step_of_lift_conj (hJ : LiftConjPreservesCharOnJ) (hJ0 : LiftConjPreservesCharVanishingOnJ) : LiftConjugationFrattiniQuotient := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAlg hl hlk hCI S hS io hio si τ hτ χ g g' hgg
  have := isIntegral_extendedTower k L A F AA l S
  have hk := keepsBaseField_of_isTowerLift hB.2.2.2.2.2.2 io hio si τ hτ
  let c := GaloisConjMulEquiv τ hk
  have hc : Continuous c := galoisConjMulEquiv_cont τ hk
  let e : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) →* (⊤ : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) :=
    (Subgroup.topEquiv).symm.toMonoidHom
  let χ' := χ.1.comp e
  have he : Continuous e := continuous_id.subtype_mk _
  have hχ' : IsOpen (χ'.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by
    have : (χ'.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) = e ⁻¹' (χ.1.ker : Set (⊤ : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)))) := by ext; exact Iff.rfl
    rw [this]; exact χ.2.preimage he
  have hcnt : ∀ ψ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) →* Multiplicative (ZMod l),
      IsOpen (ψ.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) →
      IsOpen ((ψ.comp c.toMonoidHom).ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by
    intro ψ hψ
    have : ((ψ.comp c.toMonoidHom).ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) =
        c ⁻¹' (ψ.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by ext; exact Iff.rfl
    rw [this]; exact hψ.preimage hc
  have key := character_iterate_prime_eq l c.toMonoidHom (EmbeddingFixingSubgroup io : Set _) hcnt
    (fun ψ hψ j hj => hJ k L A F AA l hB hAA hAlg hl hlk hCI S hS io hio si τ hτ ψ hψ j hj _
      (fun x => rfl))
    (fun ψ hψ h0 g => hJ0 k L A F AA l hB hAA hAlg hl hlk hCI S hS io hio si τ hτ ψ hψ h0 g _
      (fun x => rfl)) χ' hχ' g
  have hg' : g' = (⇑c.toMonoidHom)^[l] g := by
    have h1 : g' = GaloisConjMulEquiv (τ ^ l : RingAut _) (keepsBaseField_pow hk l) g :=
      AlgEquiv.ext fun x => hgg x
    rw [h1, galoisConjMulEquiv_pow]; rfl
  have : χ' g' = χ' g := by rw [hg']; exact key
  exact this

end G
end PadicSections
