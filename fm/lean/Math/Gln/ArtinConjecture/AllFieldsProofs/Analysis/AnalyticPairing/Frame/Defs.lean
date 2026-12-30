import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairingResidue
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec ArtinSoluble.L.Vec.Val ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

def mPol {n : ℕ} (Ψ : Mat K N × Mat K N → ℂ_[p]) (C : Fin n → ℂ_[p])
    (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (k : Emb p K → ℤ) : M p (Two N F) :=
  ∑ t, C t • pol₂ F Ψ (f t) (f' t) k

def mNum (f f' : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (w : Emb p K → ℕ) (x : Two N F → 𝔈.X) : ℂ_[p] :=
  F.num true f (fun σ => (w σ + N : ℕ)) (x ∘ .inl) * F.num false f' (fun σ => (w σ + N : ℕ)) (x ∘ .inr)

def mixedDiffOpPoly (f f' : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (w : Emb p K → ℕ) : MvPolynomial (Two N F) ℂ_[p] :=
  MvPolynomial.rename .inl (F.weightDetPolynomial true f fun σ => (w σ + N : ℕ)) * MvPolynomial.rename .inr (F.weightDetPolynomial false f' fun σ => (w σ + N : ℕ))

end ArtinAllFieldsProofs.AnalyticPairing.Frame
