import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorBound
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.DeepRestrictionCharacters
def ResCharDeep : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x z : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x z)
  (n : ℕ), n.Prime → Odd n → ∀ M : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ σ : LocalCorrespondence.Irr x n, ArtinGalois.EllipticPrimeRank.Ell e σ →
  ∀ U : LocalCorrespondence.WD z n, ArtinGalois.SupportRestrictionCharacters.IsResS j (r x n σ) U → ∀ (χ : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ),
  (∀ w, U.ρ w * X.val = X.val * Matrix.diagonal fun b => ((χ b w : ℂˣ) : ℂ)) → ∀ b,
  (∃ w : z.W, LocalCorrespondence.LF.deg w = 0 ∧ ((χ b w : ℂˣ) : ℂ) ≠ 1) ∧
  ∀ ψ : LocalCorrespondence.WD z 1, (∀ w, ψ.ρ w = ((χ b w : ℂˣ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) → M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ψ
def ResCharDeepC : Prop := LocalCorrespondence.LLC → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.InertialTypeConductor.CondResLow → ResCharDeep
def DeepResC2 : Prop := ResCharDeep → ArtinGalois.ConductorsOfSums.CondSumGe → ArtinGalois.DeepLocalFacts.DeepRes
end ArtinGalois.DeepRestrictionCharacters
