import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.RootPermutation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.LiftIndependence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.ClosedCriticalLocus
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.ClosedAlgebraicLocus
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.AlgebraicTowerTest
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.AlgebraicTowerSlope
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Block
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {S : D.K.Lev} (deep : S.IsDeep)
include deep

theorem Φ_iff {δ ρ η} (L : V.Lift S δ ρ η) (w : L.B) {e c : ℕ} {x : V.ι → Fin D.N → L.B} {z : EveryFieldAutomorphy.InV D → Fin D.N → PadicAlgCl p}
    (hx : ∀ u i, x u i ∣ p ^ c ∧ L.b.f (x u i) * z (V.idx u) i = p ^ e * V.q u ^ (V.𝒱.hw i + i.rev)) :
    V.Φ S (L.b.f w) z δ ρ η ↔ L.HeckePolynomialsOccur fun _ _ r => V.critTest (fun u => r.comp (L.j u)) (r w) e fun u i => r (x u i) := ArtinAllFieldsProofs.InducedTowerSupport.Iff3.Φ_iff deep L w hx

theorem Ψ_iff {δ ρ η} (L : V.Lift S δ ρ η) (𝒱') :
    V.Ψ S 𝒱' δ ρ η ↔ L.HeckePolynomialsOccur fun _ _ r => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => r.comp (L.j u))) := ArtinAllFieldsProofs.InducedTowerSupport.Iff3.Ψ_iff deep L 𝒱'

variable {E₀ : PField p} (hE : ∀ u, IntermediateField.normalClosure ℚ_[p] (V.𝒦 u) (PadicAlgCl p) ≤ E₀)
include hE

theorem closed_Φ : EveryFieldAutomorphy.Closed D S E₀ (V.Φ S) :=
  ArtinAllFieldsProofs.InducedTowerSupport.closed_phi_of V deep hE fun {_ _ _} L w {_ _ _ _} hx => Φ_iff V deep L w hx
theorem closed_Ψ (𝒱') : EveryFieldAutomorphy.Closed D S E₀ fun _ _ => V.Ψ S 𝒱' :=
  ArtinAllFieldsProofs.InducedTowerSupport.closed_psi_of V deep hE 𝒱' (fun hp j => ArtinAllFieldsProofs.InducedTowerSupport.isTest_ind_alg' V 𝒱' hp j)
    (fun hp j => ArtinAllFieldsProofs.InducedTowerSupport.isSlope_ind_alg' V 𝒱' hp j) fun {_ _ _} L => Ψ_iff V deep L 𝒱'

end ArtinAllFields.EF.An.Block
