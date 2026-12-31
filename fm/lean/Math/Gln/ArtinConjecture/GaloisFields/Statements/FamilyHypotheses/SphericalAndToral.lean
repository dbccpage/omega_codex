import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalTrace
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def QuotientOfPrincipalSeries : Prop := ArtinGalois.Par.AllL fun a _ r => ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (U : Fin n → LocalCorrespondence.WD x 1),
  LocalCorrespondence.WD.IsSum U 0 (ArtinGalois.ParahoricJacquetModule.forgetMonodromy (r x n σ)) → ∃ (C : Fin n → (x.Kˣ →* ℂˣ)) (e : Fin n ≃ Fin n)
    (T : (GL (Fin n) x.K → ℂ) →ₗ[ℂ] σ.V), (∀ k, ArtinGalois.PrincipalSeriesJacquet.ChU a (U k) (C (e k))) ∧
    T '' (ArtinGalois.PrincipalSeriesJacquet.PS C : Set (GL (Fin n) x.K → ℂ)) = Set.univ ∧
    ∀ g, ∀ f ∈ ArtinGalois.PrincipalSeriesJacquet.PS C, T (ArtinGalois.PrincipalSeriesJacquet.rr g f) = σ.π g (T f)
def SphGenN0 : Prop := ArtinGalois.Par.AllL fun _ _ r => ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic →
  (∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k y = y) → (r x n σ).N = 0
def TorDimOf : Prop := ArtinGalois.PrincipalSeriesJacquet.GenericMonodromyZeroIsPrincipalSeries → ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesMonodromyZero → QuotientOfPrincipalSeries → SphGenN0 → TorDim
end ArtinGalois.Fam
