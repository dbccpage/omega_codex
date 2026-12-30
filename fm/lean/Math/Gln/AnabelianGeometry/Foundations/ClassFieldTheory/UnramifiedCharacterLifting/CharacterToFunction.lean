import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.TransportStatements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.KummerCharacter

namespace PadicSections
namespace G

variable {E : Type} [Field E] {L : Subfield (HE.Cl E)} {H : Subgroup (HE.GK E)}
  {n : ℕ} {ζ : HE.Cl E}

noncomputable def RootOfUnityFunOfCharacter (H : Subgroup (HE.GK E)) (ζ : HE.Cl E)
    (χ : H →* Multiplicative (ZMod n)) : HE.GK E → HE.Cl E := by
  classical
  exact fun g => if hg : g ∈ H then ζ ^ (Multiplicative.toAdd (χ ⟨g, hg⟩)).val else 1

theorem rootOfUnityFunOfCharacter_mem (χ : H →* Multiplicative (ZMod n)) (h : H) :
    RootOfUnityFunOfCharacter H ζ χ h = ζ ^ (Multiplicative.toAdd (χ h)).val := by
  classical
  simp [RootOfUnityFunOfCharacter, h.2]

theorem isUnramifiedGeometricCharacter_rootOfUnityFun (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hHL : ∀ g, g ∈ H ↔ g ∈ GeometricGroupOfSubfield L)
    (χ : H →* Multiplicative (ZMod n))
    (hop : ∃ N : Subgroup (HE.GK E), IsOpen (N : Set (HE.GK E)) ∧ ∀ h : H, (h : HE.GK E) ∈ N → χ h = 1)
    (hin : ∀ h : H, ∀ w : ValuationSubring (HE.Cl E), w ≠ ⊤ → HE.InertAt (h : HE.GK E) w → χ h = 1) :
    IsUnramifiedGeometricCharacter n L (RootOfUnityFunOfCharacter H ζ χ) := by
  have : NeZero n := ⟨by omega⟩
  have one : ∀ h : H, χ h = 1 → RootOfUnityFunOfCharacter H ζ χ h = 1 := by
    intro h e
    rw [rootOfUnityFunOfCharacter_mem, e]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg k hk
    have hg' := (hHL g).mpr hg
    have hk' := (hHL k).mpr hk
    have e1 := rootOfUnityFunOfCharacter_mem (ζ := ζ) χ ⟨g, hg'⟩
    have e2 := rootOfUnityFunOfCharacter_mem (ζ := ζ) χ ⟨k, hk'⟩
    have e3 := rootOfUnityFunOfCharacter_mem (ζ := ζ) χ (⟨g, hg'⟩ * ⟨k, hk'⟩)
    simp only [Subgroup.coe_mul] at e1 e2 e3
    rw [e1, e2, e3, map_mul, toAdd_mul, ← pow_add, ZMod.val_add, ← primitiveRoot_pow_eq_pow_mod hζ]
  · intro g hg
    have hg' := (hHL g).mpr hg
    have e1 := rootOfUnityFunOfCharacter_mem (ζ := ζ) χ ⟨g, hg'⟩
    simp only at e1
    rw [e1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · obtain ⟨N, hN, hk⟩ := hop
    refine ⟨N, hN, fun g hgN hg => ?_⟩
    have hg' := (hHL g).mpr hg
    exact one ⟨g, hg'⟩ (hk ⟨g, hg'⟩ hgN)
  · intro w hw g hg hi
    have hg' := (hHL g).mpr hg
    exact one ⟨g, hg'⟩ (hin ⟨g, hg'⟩ w hw hi)

end G
end PadicSections
