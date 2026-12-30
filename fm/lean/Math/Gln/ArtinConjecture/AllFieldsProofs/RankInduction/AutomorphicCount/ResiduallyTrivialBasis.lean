import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.TwistedSpan
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.CyclotomicBasis
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.Regularity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem e3 {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k) (hp : p < C.N)
    (r r₁ : DworkFamily.St.Rep p C.N) (hT : Twisted C k w r r₁) :
    ∃ r₂, Twisted C k w r r₂ ∧
      (∀ g ∈ LimitField.ofField p k, (p : ℤ_[p]) ∣ eps p g - 1 → ∀ i j, ‖((r₂ (toAbsoluteGalois p g)).val - 1) i j‖ < 1) ∧
      Submodule.span (PadicAlgCl p) (Set.range fun g : k.fixingSubgroup => (r₂ g).val) = ⊤ := by
  obtain ⟨A, hT₂, hA⟩ := ArtinAllFieldsProofs.UnipotentResidualBasis.Flag.exists_flag hT
  exact ⟨ArtinAllFieldsProofs.UnipotentResidualBasis.Flag.conjugateRep₄ A r₁, hT₂, hA,
    ArtinAllFieldsProofs.UnipotentResidualBasis.Flag.span_conj A (ArtinAllFieldsProofs.UnipotentResidualBasis.span_top (fun a b hb P hP h => ArtinAllFieldsProofs.UnipotentResidualBasis.alg_dvd a b hb P hP h) hT)⟩

end ArtinAllFieldsProofs.EligibleFormCount
