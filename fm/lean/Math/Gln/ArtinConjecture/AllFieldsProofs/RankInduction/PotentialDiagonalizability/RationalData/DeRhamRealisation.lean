import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineRealisation.HodgeTate
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem hasHodgeTate_of_realisation (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (lam : SgK B.𝒦 E → Fin n → ℕ)
    (δ : Dat (liftLam lam) (inc h)) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E'))
    (hG : GalOnK B.𝒦 ϖ δ H ρ) :
    Crys H (toL ρ) ∧ DeR H (toL ρ) ∧ ∀ (γ : Γ p) (τ : SgK B.𝒦 E), (∀ b : B.𝒦, γ (b : Qp p) = (τ b : Qp p)) →
      HasHT H (toL ρ) γ (Finset.univ.val.map fun l => ((lam τ l : ℕ) : ℤ)) := by
  have hc := ArtinAllFieldsProofs.HodgeTateCrystallineRealisation.realCrys B.𝒦 E E' h ϖ _ δ H ρ hG
  refine ⟨hc, (PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hc, fun γ τ hγ => ?_⟩
  let σ : Sg E := ((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val
  have hσ : ∀ a : E, γ (σ a) = a := fun a => γ.apply_symm_apply (a : Qp p)
  have hL : Lies σ τ := fun b => γ.symm_apply_eq.2 (hγ b).symm
  have hex : ∃ τ' : SgK B.𝒦 E, Lies σ τ' := ⟨τ, hL⟩
  have hch : hex.choose = τ :=
    AlgHom.ext fun b => (σ : E →+* Qp p).injective ((hex.choose_spec b).trans (hL b).symm)
  have hl : liftLam lam σ = lam τ := by
    funext l
    simp only [liftLam, dif_pos hex, hch]
  have hHT := ArtinAllFieldsProofs.HodgeTateCrystallineRealisation.hasHT_of_datum (PadicHodge.bdRPlusProperties_holds p) B.𝒦 E E' h ϖ (liftLam lam) δ H ρ hG γ σ hσ
  rwa [hl] at hHT
end ArtinAllFieldsProofs.PotentialDiagonalisability
