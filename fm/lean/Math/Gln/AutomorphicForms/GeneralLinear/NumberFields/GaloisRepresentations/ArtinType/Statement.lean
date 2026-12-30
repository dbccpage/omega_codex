import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Gln.GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

open Filter

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

def ArtinType (a : Pl ℚ → Multiset ℂ) (n : ℕ) : Prop :=
  FiniteCoverTheory.Statement.IsArtin a n ∧ ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in cofinite, ∀ z ∈ a v, z ^ m = 1

def ZeroCharacter : Prop := ∀ (f : Form ℚ) (S : Finset (Pl ℚ)) (a : Pl ℚ → Multiset ℂ) (τ : ℚ →+* ℂ),
  Par f S a → HasInfinitesimalCharacter τ f.φ (Multiset.replicate f.n 0) → ArtinType a f.n

def LeastEigenvalue : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (l : Multiset ℂ) (φ : GL (Fin (n + 1)) ℝ → ℂ),
  IsMaassCuspFormGammaZero χ l φ → LapAt (MonoidHom.id _) φ ((((n : ℂ) + 1) ^ 3 - (n + 1)) / 24) → l = Multiset.replicate (n + 1) 0 ∧
    ∃ β : Pl ℚ → Multiset ℂ, ArtinType β (n + 1) ∧
      ∀ (p : ℕ) (c : ℕ → ℂ), p.Prime → (∀ j, HeckeEigen χ (p ^ j) φ (c j)) → ∃ v, q v = p ∧ IsInverseEulerSeries c (β v)

def JoinArtin : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → ZeroCharacter ∧ LeastEigenvalue

end GeneralLinearForms.Link
