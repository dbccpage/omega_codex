import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.CharacterFamilies.Main
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
namespace ArtinSoluble.X.PrincipalBernsteinBlock
variable {F : Type} [Field F] [NumberField F] {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)} {n : ℕ}

theorem exists_fam {a ε r} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1) : ∃ 𝔤 : SymplecticTransfer.Fam n v, 𝔤.IsSupercuspidalFamily₂ ∧
    Princ 𝔤 {z | ∃ i u, LocalCorrespondence.LF.deg u = 0 ∧ (U i).ρ u 0 0 = z} ∧ ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n,
      InFam 𝔤 σ.π ↔ ∀ u, LocalCorrespondence.LF.deg u = 0 → ((r _ n σ).ρ u).trace = ∑ i, (U i).ρ u 0 0 := Blk.main h U

end ArtinSoluble.X.PrincipalBernsteinBlock
