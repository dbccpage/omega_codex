import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.LatticeFunction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TensorDistribution.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N]
  (F : Model 𝔈 K)

theorem monomial_product_formula (𝔉 : Vec.Frame N F) : ∃ B : Vec.Pt K → ℤ → ℂ_[p], (∀ x d, B x d ≠ 0) ∧
    (∀ᶠ x in Vec.far 𝔈 K, B x 0 * Vec.fac F (ArtinAllFields.EF.Op.triv N) x =
      Vec.gauss F x ^ N * (p : ℂ_[p]) ^ ((((x.n / 2) * Fintype.card (Vec.Two N F) : ℕ) : ℤ) + (x.n : ℤ) * N * ∑ σ, integerWeights x.χ σ -
        (x.n : ℤ) * (N : ℤ) ^ 2 * Fintype.card (Emb p K))) ∧
    ∀ j : ℕ, ∀ᶠ x in Vec.far 𝔈 K, x.η = 1 → ∀ (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ), (∀ σ, (N : ℤ) + D σ ≤ integerWeights x.χ σ) →
    ∀ {n : ℕ} (C : Fin n → ℂ_[p]) (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]), IsSplit (monQ a b m) C f f' →
    ∀ Ψ : Vec.Mat K N × Vec.Mat K N → ℂ_[p], IsCc Ψ → (∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) →
    ∀ c : ℂ_[p], (∀ k : GL (Fin N) K × GL (Fin N) K,
        Ψ (k.1.1, k.2.1) * (sm x.χ (Matrix.GeneralLinearGroup.det (k.1 * k.2)) : ℂ_[p]) = c * (𝔉.U j).indicator 1 k) →
    ∀ α β : Pole p (F.Idx N),
      c * TensorOperatorValue F true (stdFn 𝔉 j a b m D) x α β =
        B x (deg m D) * (algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p]) *
          Vec.dil N F x.n (mPol F Ψ C f f' fun σ => integerWeights x.χ σ - D σ) (pp F α β) := ArtinAllFields.EF.An.TensorDistribution.tensorDistribution_stdFn_eq F 𝔉

end ArtinAllFieldsProofs.AnalyticPairing.Frame
