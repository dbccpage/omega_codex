import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ResiduallyTrivialRestriction.ConjugationIntoCongruence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ResiduallyTrivialRestriction.GaloisTameExtension
noncomputable section
namespace ArtinAllFieldsProofs.TameResiduallyTrivialRestriction
open ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L

variable {p : ℕ} [hp : Fact p.Prime]

theorem LTow.le {𝒦 𝒦' : PField p} (h : IsGaloisTower₂ 𝒦 𝒦') : 𝒦 ≤ 𝒦' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans hbc.1

theorem tame_main (n : ℕ) (𝒦₁ : PField p) (h1 : Plain 𝒦₁) :
    ∃ 𝒦₂ : PField p, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧
      ∀ (E : PField p) (ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p)), FiniteDimensional ℚ_[p] E →
        (∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1) → PadicHodge.IsRepL 𝒦₁.fixingSubgroup ρ →
        (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) →
        ∃ X : GL (Fin (n + 1)) (PadicAlgCl p), IsLiftQ (fun s : 𝒦₂.fixingSubgroup => (X⁻¹ * ρ s * X).val) := by
  obtain ⟨𝒦₂, hT, h2, hk⟩ := tame_kill 𝒦₁ h1 ((p ^ 2) ^ ((n + 1) * (n + 1)))
  refine ⟨𝒦₂, hT, h2, fun E ρ hfd hres hρ hval => ?_⟩
  haveI := hfd
  haveI := h1.fd
  have hle : 𝒦₂.fixingSubgroup ≤ 𝒦₁.fixingSubgroup := IntermediateField.fixingSubgroup_antitone (LTow.le hT)
  have hc : IsCompact (𝒦₁.fixingSubgroup : Set (PadicHodge.Γ p)) := (IntermediateField.fixingSubgroup_isClosed 𝒦₁).isCompact
  obtain ⟨X, hX⟩ := conj_small (E := E) hres hc hle hρ hval (fun Q _ _ hQ f hf s hs => hk Q hQ f hf s hs)
  refine ⟨X, ⟨fun a b => ?_, ?_, fun s i k => hX s.1 s.2 i k⟩⟩
  · change (X⁻¹ * ρ (a.1 * b.1) * X).val = (X⁻¹ * ρ a.1 * X).val * (X⁻¹ * ρ b.1 * X).val
    rw [← Units.val_mul, hρ.2.1 a.1 (hle a.2) b.1 (hle b.2)]
    congr 1
    group
  · have h0 : Continuous fun s : 𝒦₂.fixingSubgroup => (ρ s.1).val :=
      continuousOn_iff_continuous_domRestrict.1 (hρ.2.2.mono hle)
    have h3 : Continuous fun s : 𝒦₂.fixingSubgroup =>
        (X⁻¹ : GL (Fin (n + 1)) (PadicAlgCl p)).val * (ρ s.1).val * X.val :=
      (continuous_const.matrix_mul h0).matrix_mul continuous_const
    refine h3.congr fun s => ?_
    simp [Units.val_mul]

end ArtinAllFieldsProofs.TameResiduallyTrivialRestriction
