import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.GaloisSubring
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.ResidueLemmas

namespace PadicSections
namespace G

theorem mem_residue_range_of_fixed_only_by_one_via_galois {T' Lb RA : Type} [Field T'] [Field Lb] [Field RA] [Algebra Lb RA]
    (W : ValuationSubring T') (f : IsLocalRing.ResidueField W →+* RA)
    (T : IntermediateField Lb RA) [IsGalois Lb T]
    (hin : ∀ a : W, f (IsLocalRing.residue W a) ∈ T)
    (hbase : ∀ x : Lb, ∃ a : W, f (IsLocalRing.residue W a) = algebraMap Lb RA x)
    (hfix : ∀ τ : T ≃ₐ[Lb] T, (∀ a : W, τ ⟨_, hin a⟩ = ⟨_, hin a⟩) → τ = 1) :
    ∀ z ∈ T, ∃ a : W, f (IsLocalRing.residue W a) = z := by
  let φ : W →+* T := RingHom.codRestrict (f.comp (IsLocalRing.residue W)) T (fun a => hin a)
  have hφ : ∀ r, (φ r : RA) = f (IsLocalRing.residue W r) := fun r => rfl
  have hK : ∀ x : Lb, ∃ r, φ r = algebraMap Lb T x := by
    intro x
    obtain ⟨a, ha⟩ := hbase x
    exact ⟨a, Subtype.ext (by rw [hφ, ha]; rfl)⟩
  have hinv : ∀ r, φ r ≠ 0 → ∃ r', φ r' = (φ r)⁻¹ := by
    intro r hr
    have hr' : f (IsLocalRing.residue W r) ≠ 0 := by
      intro h0; apply hr; apply Subtype.ext
      rw [hφ, h0, IntermediateField.coe_zero]
    obtain ⟨r', h⟩ := exists_residue_map_eq_inv W f r hr'
    refine ⟨r', Subtype.ext ?_⟩
    rw [IntermediateField.coe_inv, hφ, hφ]
    exact h
  intro z hz
  obtain ⟨r, hr⟩ := surjective_of_fixed_only_by_one_via_galois φ hK hinv (fun τ hτ => hfix τ (fun a => hτ a)) ⟨z, hz⟩
  exact ⟨r, congrArg Subtype.val hr⟩

end G
end PadicSections
