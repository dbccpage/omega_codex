import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Approximation.Limit
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S}

theorem exists_approx {O O' : Type} [CommRing O] [IsCNL O] [IsDomain O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [PComplete p O] [Finite (ResidueField O)]
    [CommRing O'] [IsCNL O'] [IsDomain O'] [CharZero O'] [Algebra ℤ_[p] O'] [Module.Finite ℤ_[p] O'] (ι : O →ₐ[ℤ_[p]] O') [IsLocalHom ι]
    {z : Rep p n O} (hz : IsRep D.E D.K.G S.set z) (st : Stout D (z.map ι)) (t0 : ∀ j, z.t j ≠ 0) {Y : ParallelSolutionData M n O} (hY : Y.AtLim) (fr : Frames Y z)
    {Y' : ℕ → ParallelSolutionData M n O} {e : ℕ} (h : ∀ᶠ m in NatHyperfilter, (Y' m).AtStage m ∧ (∀ u i, (Y' m).wt u i ^ p ^ e = 1) ∧ ∀ v, opow (Y' m).t ((Y' m).x (ofAbsGaloisRat p (M.τ v m))) (p ^ e) = 1)
    (t : ∀ j, Conv (fun m => (Y' m).t j) (Y.t j)) (j : ∀ v i k, Conv (fun m => (Y' m).j v i k) (Y.j v i k))
    (x : ∀ s, ofSeq p s ∈ D.k → ∀ i k, Conv (fun m => (Y' m).x (ofAbsGaloisRat p (s m)) i k) (Y.x (ofSeq p s) i k)) :
    ∃ Z : ℕ → Rep p n O, IsApprox S (z.map ι) M.lev fun m => (Z m).map ι :=
  ApproximationAlgebra.limit ι hz st t0 hY fr h t j x

end ArtinAllFields.EF.MC.ParallelDensity
