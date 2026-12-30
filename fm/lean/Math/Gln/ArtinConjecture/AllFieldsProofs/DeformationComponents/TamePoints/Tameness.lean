import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.TameVanishing
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.Conjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem le_of_lTow {𝒦 𝒦' : PField p} (h : IsGaloisTower₂ 𝒦 𝒦') : 𝒦 ≤ 𝒦' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans hbc.1

theorem tamePoint_tameness : ST.plainTowerTameRescaling (p := p) := by
  intro n 𝒦₁ h1
  obtain ⟨𝒦₂, hT, h2, hk⟩ := tamePoint_tame_vanishing 𝒦₁ h1 ((p ^ 2) ^ ((n + 1) * (n + 1)))
  refine ⟨𝒦₂, hT, h2, ?_⟩
  intro E ρ hfd hres hρ hval
  haveI := hfd
  haveI := h1.fd
  have hle : 𝒦₂.fixingSubgroup ≤ 𝒦₁.fixingSubgroup := IntermediateField.fixingSubgroup_antitone (le_of_lTow hT)
  have hc : IsCompact (𝒦₁.fixingSubgroup : Set (PadicHodge.Γ p)) := (IntermediateField.fixingSubgroup_isClosed 𝒦₁).isCompact
  exact tamePoint_conjugation n E _ _ ρ hfd hres hc hle hρ hval (fun Q _ _ hQ f hf s hs => hk Q hQ f hf s hs)

end ArtinAllFieldsProofs.CrystallinePath
