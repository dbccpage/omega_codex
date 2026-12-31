import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]

theorem constantCoeff_surjective : Function.Surjective (WittVector.constantCoeff : WittVector p κ →+* κ) :=
  fun x => ⟨WittVector.teichmuller p x, WittVector.teichmuller_coeff_zero p x⟩

theorem constantCoeff_comp_teich :
    ((WittVector.constantCoeff : WittVector p κ →+* κ) : WittVector p κ →* κ).comp (ArtinAllFields.Tr.teich p κ) = Units.coeHom κ :=
  MonoidHom.ext fun a => WittVector.teichmuller_coeff_zero p (a : κ)

theorem isAdicComplete_maximalIdeal [PerfectRing κ p] :
    IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p κ)) (WittVector p κ) := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer (p : WittVector p κ)).1 (WittVector.irreducible p)]
  infer_instance

end ArtinAllFieldsProofs.SmithTheoryCounting
