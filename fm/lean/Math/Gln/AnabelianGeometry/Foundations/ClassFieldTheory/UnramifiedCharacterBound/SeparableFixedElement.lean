import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.InvariantFieldStatement

noncomputable section

namespace PadicSections
namespace G

open HE

theorem mem_of_isSeparable_of_geometricGroup_fixed_via_galois {E : Type} [Field E] (L0 : Subfield (HE.Cl E))
    (hE : ∀ a : E, algebraMap E (HE.Cl E) a ∈ L0) (z : HE.Cl E) (hz : IsSeparable E z)
    (hfix : ∀ g : HE.GK E, g ∈ GeometricGroupOfSubfield L0 → g z = z) : z ∈ L0 := by
  let Es := separableClosure E (HE.Cl E)
  let L0' : IntermediateField E (HE.Cl E) := L0.toIntermediateField hE
  let F : IntermediateField E Es := L0'.comap Es.val
  have key := InfiniteGalois.fixedField_fixingSubgroup F
  let q := ringExpChar E
  have hq : ExpChar (HE.Cl E) q := expChar_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective q
  have hmem : (⟨z, hz⟩ : Es) ∈ IntermediateField.fixedField F.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    let τ := σ.liftNormal (HE.Cl E)
    have hτ : ∀ y : Es, τ (y : HE.Cl E) = ((σ y : Es) : HE.Cl E) :=
      fun y => σ.liftNormal_commutes (HE.Cl E) y
    have hτL : τ ∈ GeometricGroupOfSubfield L0 := by
      intro w hw
      obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Es q w
      have hyF : y ∈ F := by
        show ((y : Es) : HE.Cl E) ∈ L0
        have : ((y : Es) : HE.Cl E) = w ^ q ^ n := hy
        rw [this]
        exact L0.pow_mem hw _
      have hσy : σ y = y := (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ y hyF
      have h1 : τ (w ^ q ^ n) = w ^ q ^ n := by
        have : ((y : Es) : HE.Cl E) = w ^ q ^ n := hy
        rw [← this, hτ y, hσy]
      rw [map_pow] at h1
      exact iterateFrobenius_inj (HE.Cl E) q n h1
    apply Subtype.ext
    rw [← hτ ⟨z, hz⟩]
    exact hfix τ hτL
  rw [key] at hmem
  exact hmem

end G
end PadicSections

end
