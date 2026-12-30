import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IntegralModels.FiniteQuotient
import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntegralModelContinuity
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes33
noncomputable section
namespace ArtinGaloisProofs.IntegralModelContinuity
variable {p : ℕ} [Fact p.Prime]

theorem typeDc {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] {δ s : Qb} {F : Fld}
    {ι : Type} {Q : ℕ → FrobeniusTameData ι} {r0 : Rep p (OE E)} {d : ι → A} {ρ : (ℕ → G) → GL (Fin p) A}
    (fd : FiniteDimensional ℚ_[p] E) (hA : FiniteDimensional E A) (h : DeformationOfType E A δ s F Q r0 d ρ) :
    IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ := by
  obtain ⟨A₀, f, ρ₀, h1, h2, h3, h4⟩ := h.model
  exact ⟨⟨A₀, f, ρ₀, h1, fin_ker fd f h1, h2, h3, h4⟩, h.red, h.crys⟩

theorem continuousLift_of_lift {S : NewtonLiftingData p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra S.E A] {ι : Type} {Q : ℕ → FrobeniusTameData ι}
    {r₀ : Rep p (OE S.E)} {d : ι → A} {ρ : (ℕ → G) → GL (Fin p) A} (hA : FiniteDimensional S.E A)
    (h : IsIntegralSeedLift S A Q r₀ d ρ) : IsContinuousIntegralSeedLift S A Q r₀ d ρ := by
  obtain ⟨A₀, f, ρ₀, h1, h2, h3, h4⟩ := h.model
  exact ⟨⟨A₀, f, ρ₀, h1, fin_ker S.fd f h1, h2, h3, h4⟩, h.red⟩

theorem continuousDeformationInputs_of_imp {d1 : ArtinGalois.Data.I1} {d2 : ArtinGalois.Data.I2 d1} {d3 : ArtinGalois.Data.I3 p d1 d2} {d4 : ArtinGalois.Data.I4 d3}
    {d5 : ArtinGalois.Data.I5 d4} {d6 : ArtinGalois.Data.I6 d5} {d7 : ArtinGalois.Data.I7 d6} {d8 : ArtinGalois.Data.I8 d7} {d9 : ArtinGalois.Data.I9 d8}
    {S : NewtonLiftingData p} {r₀ : Rep p (OE S.E)} {ι : Type} {Q : ℕ → FrobeniusTameData ι} {Gm : Germ S.E ι}
    (h : Imp d9 S r₀ Q Gm) : ContinuousDeformationInputs d9 S r₀ Q Gm :=
  ⟨fun A _ _ _ hJ π hπ => by
    obtain ⟨ρ, hL, h2, h3, h4⟩ := h.jets A hJ π hπ
    exact ⟨ρ, continuousLift_of_lift hJ.fin hL, h2, h3, h4⟩⟩

theorem impOf {d1 : ArtinGalois.Data.I1} {d2 : ArtinGalois.Data.I2 d1} {d3 : ArtinGalois.Data.I3 p d1 d2} {d4 : ArtinGalois.Data.I4 d3}
    {d5 : ArtinGalois.Data.I5 d4} {d6 : ArtinGalois.Data.I6 d5} {d7 : ArtinGalois.Data.I7 d6} {d8 : ArtinGalois.Data.I8 d7} {d9 : ArtinGalois.Data.I9 d8}
    {S : NewtonLiftingData p} {r₀ : Rep p (OE S.E)} {ι : Type} {Q : ℕ → FrobeniusTameData ι} {Gm : Germ S.E ι}
    (h : ContinuousDeformationInputs d9 S r₀ Q Gm) : Imp d9 S r₀ Q Gm :=
  ⟨fun A _ _ _ hJ π hπ => by
    obtain ⟨ρ, hL, h2, h3, h4⟩ := h.jets A hJ π hπ
    obtain ⟨A₀, f, ρ₀, k1, -, k2, k3, k4⟩ := hL.model
    exact ⟨ρ, ⟨⟨A₀, f, ρ₀, k1, k2, k3, k4⟩, hL.red⟩, h2, h3, h4⟩⟩

end ArtinGaloisProofs.IntegralModelContinuity

theorem ArtinGalois.Sel.toC_holds : ArtinGalois.Sel.ToC := by
  unfold ArtinGalois.Sel.ToC
  intro p _ E A _ _ _ δ s F ι Q r0 d ρ fd hA h
  exact ArtinGaloisProofs.IntegralModelContinuity.typeDc fd hA h

theorem ArtinGalois.Sel.impToC_holds : ArtinGalois.Sel.ImpToC := by
  unfold ArtinGalois.Sel.ImpToC
  intro C h p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hι
  obtain ⟨E₀, hE₀, H⟩ := h p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hι
  refine ⟨E₀, hE₀, fun d10 S x₀ x₁ r₀ r₁ hle hat d11 Q hQ hok => ?_⟩
  obtain ⟨Gm, hI, hF⟩ := H d10 S x₀ x₁ r₀ r₁ hle hat d11 Q hQ hok
  exact ⟨Gm, ArtinGaloisProofs.IntegralModelContinuity.continuousDeformationInputs_of_imp hI, hF⟩

theorem ArtinGalois.Sel.integralModelContinuityTransfer_holds : ArtinGalois.Sel.IntegralModelContinuityTransfer := by
  unfold ArtinGalois.Sel.IntegralModelContinuityTransfer
  intro h p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hat d11 Q hQ hok Gm hI A _ _ _ hJ π hπ
  obtain ⟨ρ, hT, hP⟩ := h p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hat d11 Q hQ hok Gm
    (ArtinGaloisProofs.IntegralModelContinuity.impOf hI) A hJ π hπ
  exact ⟨ρ, ArtinGaloisProofs.IntegralModelContinuity.typeDc S.fd hJ.fin hT, hP⟩

theorem ArtinGalois.Sel.rigidityOfContinuousRigidity_holds : ArtinGalois.Sel.RigidityOfContinuousRigidity := by
  unfold ArtinGalois.Sel.RigidityOfContinuousRigidity
  intro C h p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  obtain ⟨E₀, hE₀, H⟩ := h p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hE
  refine ⟨E₀, hE₀, fun d10 S x₀ x₁ r₀ r₁ hle hat d11 Q hQ hok hfull A _ _ _ hJ d hd ρ ρ' h1 h2 => ?_⟩
  exact H d10 S x₀ x₁ r₀ r₁ hle hat d11 Q hQ hok hfull A hJ d hd ρ ρ'
    (ArtinGaloisProofs.IntegralModelContinuity.typeDc S.fd hJ.fin h1) (ArtinGaloisProofs.IntegralModelContinuity.typeDc S.fd hJ.fin h2)
