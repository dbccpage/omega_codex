import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GaussValuation
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_specialization_residues_mem_base {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {p : ℕ} (hU : IsUniversalDomain p K k Ω) :
    ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ ∀ a b, s.SpecializesTo₂ a b → b ∈ k0 K k Ω := by
  let R : Subring Ω := (k0 K k Ω).toSubalgebra.toSubring
  let L' : Subfield Ω := (k0 K k Ω).toSubfield
  haveI : IsAlgClosed k := hU.2.1.isAlgClosed
  have hL : IsAlgClosed L' := by
    let e0 : k ≃ₐ[K] (k0 K k Ω) := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)
    let e1 : k ≃+* L' := e0.toRingEquiv
    exact IsAlgClosed.of_ringEquiv k L' e1
  obtain ⟨s, hs1, hs2⟩ := ringHomExtendsToSpecialization_holds Ω R L' R.subtype hL (fun a => a.2)
  exact ⟨s, fun c hc => hs1 ⟨c, hc⟩, fun a b h => hs2 a b h⟩

end PadicSections.G.ThetaVarieties
