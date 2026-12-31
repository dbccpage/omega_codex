import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WeilDeligne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.TransportUniqueness
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.DegreeInExtension
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.InertiaInvariants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.EpsilonFactorTransport
open ArtinGaloisProofs.ConjugateCompletionIso

theorem llc : LocalCorrespondence.LLC := RegularReciprocity.LocalGlobal₂.locSan.1

section gen
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mem_map_X (X : GL (Fin n) ℂ) (S : Submodule ℂ (Fin n → ℂ)) (a : Fin n → ℂ) :
    a ∈ S.map X.val.mulVecLin ↔ X⁻¹.val *ᵥ a ∈ S := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [Matrix.mulVec_mulVec] using hb
  · intro h
    exact ⟨_, h, by simp [Matrix.mulVec_mulVec]⟩

theorem detOn_congr' {A B : LocalCorrespondence.Mat n} {S : Submodule ℂ (Fin n → ℂ)} (hA : ArtinGaloisProofs.SubspaceDeterminants.Stab A S)
    (h : ∀ a ∈ S, A *ᵥ a = B *ᵥ a) : LocalCorrespondence.detOn A S = LocalCorrespondence.detOn B S := by
  have hB : ArtinGaloisProofs.SubspaceDeterminants.Stab B S := fun a ha => by
    have := hA a ha
    simp only [Matrix.mulVecLin_apply] at this ⊢
    rwa [← h a ha]
  rw [ArtinGaloisProofs.SubspaceDeterminants.detOn_def hA, ArtinGaloisProofs.SubspaceDeterminants.detOn_def hB]
  congr 1
  refine LinearMap.ext fun a => Subtype.ext ?_
  simp only [LinearMap.restrict_coe_apply, Matrix.mulVecLin_apply]
  exact h a.1 a.2

theorem frob_fix (V : LocalCorrespondence.WD x n) {Φ₁ Φ₂ : x.W} (h₁ : LocalCorrespondence.LF.deg Φ₁ = -1) (h₂ : LocalCorrespondence.LF.deg Φ₂ = -1)
    (a : Fin n → ℂ) (ha : a ∈ V.inv) : V.ρ Φ₁ *ᵥ a = V.ρ Φ₂ *ᵥ a := by
  have hd : LocalCorrespondence.LF.deg (Φ₁⁻¹ * Φ₂) = 0 := by
    rw [ArtinGaloisProofs.SubspaceDeterminants.deg_mul, ArtinGaloisProofs.SubspaceDeterminants.deg_inv, h₁, h₂]; norm_num
  have e : Φ₂ = Φ₁ * (Φ₁⁻¹ * Φ₂) := by group
  rw [e, map_mul, ← Matrix.mulVec_mulVec, (ArtinGaloisProofs.SubspaceDeterminants.mem_inv.1 ha) _ hd]

theorem ratio_frob (V : LocalCorrespondence.WD x n) {Φ₁ Φ₂ : x.W} (h₁ : LocalCorrespondence.LF.deg Φ₁ = -1) (h₂ : LocalCorrespondence.LF.deg Φ₂ = -1) (c : ℂ) :
    LocalCorrespondence.detOn (c • V.ρ Φ₁) V.inv / LocalCorrespondence.detOn (c • V.ρ Φ₁) V.inertiaInvariantsKerMonodromy =
      LocalCorrespondence.detOn (c • V.ρ Φ₂) V.inv / LocalCorrespondence.detOn (c • V.ρ Φ₂) V.inertiaInvariantsKerMonodromy := by
  have e1 := detOn_congr' (ArtinGaloisProofs.SubspaceDeterminants.stab_smul (ArtinGaloisProofs.SubspaceDeterminants.inv_stab V Φ₁) c)
    (B := c • V.ρ Φ₂) fun a ha => by rw [Matrix.smul_mulVec, Matrix.smul_mulVec, frob_fix V h₁ h₂ a ha]
  have e2 := detOn_congr' (ArtinGaloisProofs.SubspaceDeterminants.stab_smul (ArtinGaloisProofs.SubspaceDeterminants.inertiaMonodromyInvariants_stable V Φ₁) c)
    (B := c • V.ρ Φ₂) fun a ha => by rw [Matrix.smul_mulVec, Matrix.smul_mulVec, frob_fix V h₁ h₂ a ha.1]
  rw [e1, e2]

theorem tr_tw (V : LocalCorrespondence.WD x n) (s : ℂ) : (ArtinGaloisProofs.NormTwistWeilDeligne.twistWeilDeligne₄ V s).tr = V.tr * LocalCorrespondence.LF.nrm s := by
  funext w
  show Matrix.trace (LocalCorrespondence.LF.nrm s w • V.ρ w) = (V.ρ w).trace * LocalCorrespondence.LF.nrm s w
  rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
end gen
end ArtinGaloisProofs.EpsilonFactorTransport
