import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.AdditiveFunctionsOnCurves
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] {U : Unif p K} {N : ℕ}

def Cover.RankOne {ι : Type} [Fintype ι] (G : Cover p K ι) : Prop :=
  ∀ (τ : Emb p K) (f : G.X →+ ℂ_[p]), ⇑f ∈ G.D.hol → (∀ (a : K) x, f (a • x) = τ a * f x) → ∃ c, ∀ x, f x = c * G.q τ x

theorem Tower.rankOne (T : Tower U N) (hU : U.π = p) {j} (h : j < N) : (T.G j h.le).RankOne :=
  FrobeniusEigenfunction.std_rank (Tower₄.slope U j.succ_ne_zero (by rw [T.rank]; omega)) (T.isStd j h)

theorem Cover.IsMult.rankOne {ι : Type} [Fintype ι] {G : Cover p K ι} {w c} (h : G.IsMult w c) : G.RankOne := FrobeniusEigenfunction.mult_rank h

end ArtinSoluble.C.Rec
