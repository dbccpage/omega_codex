import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.NumeratorOperator
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.SeparatedProducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec ArtinSoluble.L.Vec.Val ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

theorem exists_split (Q : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) :
    ∃ (n : ℕ) (C : Fin n → ℂ_[p]) (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]), IsSplit Q C f f' := by
  obtain ⟨n, g, g', e⟩ := SplitSep.Sep.expand fun σ => SplitSep.Sep.poly (Q σ)
  exact ⟨n, fun _ => 1, g, g', fun A B => (e A B).trans (by simp only [one_mul])⟩

end ArtinAllFieldsProofs.AnalyticPairing.Frame
