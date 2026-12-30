import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Statement

open NumberField Filter

namespace GeneralLinearForms.Link.ST

def OfVariety (a : ℕ → Multiset ℂ) : Prop := ∃ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) ℤ)) (N : ℕ) (α : ℕ → ℕ → Multiset ℂ) (j : ℕ),
  GaussianCohomology.Weil.SmoothEquations (MvPolynomial.map (Int.castRingHom ℚ) '' S) c ∧ Counts d c S N α ∧ j ≤ 2 * d ∧ a = normalised α j

def JoinLawVarieties : Prop := ∀ (J : Type) [Fintype J] (a : J → ℕ → Multiset ℂ), (∀ i, OfVariety (a i)) →
  ∃ (n : J → ℕ) (G : Subgroup (UnitaryGroupProduct₂ n)), LawIn n (fun i (v : NumberFieldPrime ℚ) => a i v.asIdeal.absNorm) G

variable {K : Type} [Field K] [NumberField K]

def OfVarietyAt (a : NumberFieldPrime K → Multiset ℂ) : Prop := ∃ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))) (α : NumberFieldPrime K → ℕ → Multiset ℂ) (j : ℕ),
  GaussianCohomology.Weil.SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' S) c ∧ (∀ᶠ v in cofinite, CountsAt K d S v (α v)) ∧ j ≤ 2 * d ∧
    a = fun v => (α v j).map fun x : ℂ => x / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ)

variable (K) in
def JoinLawAt : Prop := ∀ (J : Type) [Fintype J] (a : J → NumberFieldPrime K → Multiset ℂ), (∀ i, OfVarietyAt (a i)) → ∃ (n : J → ℕ) (G : Subgroup (UnitaryGroupProduct₂ n)), LawIn n a G

end GeneralLinearForms.Link.ST
