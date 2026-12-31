import Gln.GaussianModel.Cohomology.Weil.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesisStatement

open NumberField Filter RamanujanSelberg MvPolynomial

noncomputable section
namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def Counts (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) ℤ)) (N : ℕ) (α : ℕ → ℕ → Multiset ℂ) : Prop := ∀ p ≥ N, p.Prime → (∀ j, ∀ a ∈ α j p, ‖a‖ ^ 2 = p ^ j) ∧
  ∀ (K : Type) [Field K] [Finite K] (m : ℕ), Nat.card K = p ^ m →
    ({x : Projectivization K (Fin (d + c + 1) → K) | ∀ f ∈ S, aeval x.rep f = 0}.ncard : ℂ) = ∑ j ∈ .range (2 * d + 1), (-1) ^ j * ((α j p).map (· ^ m)).sum

def normalised (α : ℕ → ℕ → Multiset ℂ) (j p : ℕ) : Multiset ℂ := (α j p).map (· / (√p ^ j : ℝ))

def AllVarieties (P : (ℕ → Multiset ℂ) → Prop) : Prop := ∀ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) ℤ)), GaussianCohomology.Weil.SmoothEquations (map (Int.castRingHom ℚ) '' S) c →
  (∃ N α, Counts d c S N α) ∧ ∀ N α, Counts d c S N α → ∀ j ≤ 2 * d, P (normalised α j)

def HasCompletion (a : ℕ → Multiset ℂ) : Prop := ∃ (β : Nat.Primes → Multiset ℂ) (χ : WeilReal → ℂ) (μ : Multiset ℂ), (∀ᶠ p : Nat.Primes in cofinite, β p = a p) ∧
  (∀ p, χ 1 = (β p).card ∧ ∀ z ∈ β p, ‖z‖ = 1) ∧ HasShifts χ μ ∧ Nonempty (Completion β μ)

def IsAutomorphic {K : Type} [Field K] [NumberField K] (a : Pl K → Multiset ℂ) : Prop := ∃ (Y : RealIsobaricSum K) (S : Finset (Pl K)), Y.Unitary ∧ (∀ i, (Y.f i).Tempered) ∧
  (∀ v ∉ S, Y.HasIsobaricSatakeParameters v (a v)) ∧ Critical S a ∧ AllCompletions S a ∧ ∃ (S₀ : Finset (Pl ℚ)) (S' : Finset (Pl K)) (T : Multiset ℝ) (L : ℂ → ℂ), S ⊆ S' ∧ (∀ w, w ∈ S' ↔ w.under (𝓞 ℚ) ∈ S₀) ∧
    IsEuler S' (fun v => eulerFactorPolynomial (a v)) L ∧ Completes (Module.finrank ℚ K * Y.rank) S₀ T L

def VarietiesOver (K : Type) [Field K] [NumberField K] : Prop :=
  AllVarieties fun a => IsAutomorphic fun w : Pl K => (a (Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal)).map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ))

def JoinVarieties : Prop := AllVarieties HasCompletion ∧
  (FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) →
      AllVarieties (fun a => IsAutomorphic fun v : Pl ℚ => a (Ideal.absNorm v.asIdeal)) ∧ VarietiesOver GaussianRationalField ∧
      (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → VarietiesOver K) ∧
      (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K], Tower K → VarietiesOver K))

end GeneralLinearForms.Link
