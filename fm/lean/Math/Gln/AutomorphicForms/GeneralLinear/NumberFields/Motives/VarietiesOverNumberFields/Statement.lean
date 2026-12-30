import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Statement

open NumberField Filter RamanujanSelberg MvPolynomial

namespace GeneralLinearForms.Link
variable (K : Type) [Field K] [NumberField K]

def pointsOver {ι : Type} (S : Set (MvPolynomial ι (𝓞 K))) (E : Type) [Field E] : Set ((𝓞 K →+* E) × Projectivization E (ι → E)) := {x | ∀ f ∈ S, eval₂ x.1 x.2.rep f = 0}

def CountsOver (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))) (N : ℕ) (α : ℕ → ℕ → Multiset ℂ) : Prop := ∀ p ≥ N, p.Prime → (∀ j, ∀ a ∈ α j p, ‖a‖ ^ 2 = p ^ j) ∧
  ∀ (E : Type) [Field E] [Finite E] (m : ℕ), Nat.card E = p ^ m → ((pointsOver K S E).ncard : ℂ) = ∑ j ∈ .range (2 * d + 1), (-1) ^ j * ((α j p).map (· ^ m)).sum

def AllVarietiesOver (P : (ℕ → Multiset ℂ) → Prop) : Prop := ∀ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (map (algebraMap (𝓞 K) K) '' S) c → (∃ N α, CountsOver K d c S N α) ∧ ∀ N α, CountsOver K d c S N α → ∀ j ≤ 2 * d, P (normalised α j)

def JoinVarietiesOver : Prop := AllVarietiesOver K HasCompletion ∧
  (FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → AllVarietiesOver K fun a => IsAutomorphic fun v : Pl ℚ => a (Ideal.absNorm v.asIdeal))

end GeneralLinearForms.Link
