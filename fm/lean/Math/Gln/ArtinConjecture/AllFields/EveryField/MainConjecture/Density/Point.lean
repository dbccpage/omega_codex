import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.PointMain
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : Rep p n R} {Y : ParallelSolutionData M n R}
open RankInduction₂ LocalAtP

theorem exists_sum (sum : HasSum A 𝔭) : ∀ᶠ S in RankInduction₂.far A, ∀ (R : Type) [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] P (Z : Rep p n R) (M : Mark D S) (Y : ParallelSolutionData M n R),
    Hyp S A X 𝔭 P Z → IsMarkingDictionary P Y → ∃ 𝔵 : Ideal R, 𝔵.IsPrime ∧ IsSum Y 𝔵 :=
  (em (IsPBase 0 A 𝔭 X)).elim (PointIntegrality.sum ‹_›) fun c => .of_forall fun _ _ _ _ _ _ _ _ _ h => (c h.isBase).elim

theorem Hyp.integral (h : Hyp S A X 𝔭 P Z) (k : IsMarkingDictionary P Y) (H : ∀ c (Λ : Type) [CommRing Λ] [IsCNL Λ] (f : Λ →+* R), IsLocalHom f → (∀ v i, P.η v i ∈ f.range) →
    (∀ (v : WildPrime D.K) (g : Gal.Dec v.1) i, g.1.1 ∈ v.1.place.I → P.δ v g i ∈ f.range) → f.IsIntegralElem (P.dat.co c)) : Y.Integral :=
  PointIntegrality.exists_integral ‹Hyp S A X 𝔭 P Z› ‹_› ‹_›

end ArtinAllFields.EF.MC.ParallelDensity
