import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def ForallTotallyComplexField (T : ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [NumberField K], Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], (∃ ζ : K, IsPrimitiveRoot ζ l) → T l K
section
variable (l : ℕ) {K : Type} [Field K] [NumberField K] (d : Ideal (𝓞 K) → Multiplicative (ZMod l))
def C0 : Prop := ∀ ν : 𝓞 K, IsNonzeroCoprimeIdeal l (Ideal.span {ν}) → om d (Ideal.span {ν}) = 1
def C1 : Prop := ∀ (ν : 𝓞 K) I J (n : ℕ), Ideal.span {ν} = I * J → IsNonzeroCoprimeIdeal l I → (l : 𝓞 K) ^ n ∈ J → om d I = 1
def TrivialOffCoprimeMaximal : Prop := ∀ I, ¬ (I.IsMaximal ∧ IsNonzeroCoprimeIdeal l I) → d I = 1
variable (K) (Ω : Type) [Field Ω] [Algebra K Ω]
def X0 : Set ((Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l)) := {ψ | IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) ∧ ∃ d, Fd l ψ d}
def X1 : Set ((Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod l)) := {ψ | ψ ∈ X0 l K Ω ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (l : 𝓞 Ω) ∈ w → MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker}
def sz : ℕ := {v : Ideal (𝓞 K) | v.IsMaximal ∧ (l : 𝓞 K) ∈ v}.ncard + InfinitePlace.nrComplexPlaces K
end
def RootsOfUnityInQuotientBound : Prop := ForallTotallyComplexField fun l _ K _ _ => ∀ M ≥ 3 * l, Nat.card {x : 𝓞 K ⧸ Ideal.span {(l : 𝓞 K) ^ M} | x ^ l = 1} ≤ l ^ (sz l K + InfinitePlace.nrComplexPlaces K)
def ManyKummerCharacters : Prop := ForallTotallyComplexField fun l _ K _ _ => ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], (l : ℕ∞) ^ sz l K * {d : Ideal (𝓞 K) → _ | TrivialOffCoprimeMaximal l d ∧ C1 l d}.encard ≤ (X0 l K Ω).encard
def FewRayCharacters : Prop := ForallTotallyComplexField fun l _ K _ _ => ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], {d : Ideal (𝓞 K) → Multiplicative (ZMod l) | TrivialOffCoprimeMaximal l d ∧ ∃ M, IsTrivialOnRay (l ^ (M + 1)) d}.encard ≤ (l : ℕ∞) ^ sz l K * (X1 l K Ω).encard
def SplitCharactersKillPrimesOverL : Prop := ForallTotallyComplexField fun l _ K _ _ => ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], ∀ ψ ∈ X1 l K Ω, ∀ d, Fd l ψ d → C1 l d
def RayCharacterExistence : Prop := ForallTotallyComplexField fun l _ K _ _ => ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] d, C0 l d → ∃ ψ ∈ X0 l K Ω, Fd l ψ d ∧ (C1 l d → ψ ∈ X1 l K Ω)
def TotallyComplexCharacterExistence : Prop := ∀ (l : ℕ) [Fact l.Prime] (K Ω : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] d, C0 l d →
  ∃ ψ ∈ X0 l K Ω, Fd l ψ d ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → w.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker
def LFunctionAtOneLowerBound : Prop := ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ^ 2 ≠ 1 → c * (N : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖
open Classical in
def ZetaQuotientFormula : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (n + 1)} ℚ K] (s : ℝ), p ≠ 2 → 1 < s →
  dedekindZeta K s = dedekindZeta (maximalRealSubfield K) s * ∏ χ : DirichletCharacter ℂ (p ^ (n + 1)) with χ.Odd, χ.LFunction s
def CyclotomicClassNumberStatement : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ n, ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (n + 1)} ℚ K], classNumber K ≠ 1
def OfH : Prop := (RootsOfUnityInQuotientBound → FewRayCharacters) ∧ (ManyKummerCharacters → FewRayCharacters → SplitCharactersKillPrimesOverL → RayCharacterExistence) ∧ (RayCharacterExistence → TotallyComplexCharacterExistence) ∧ (LFunctionAtOneLowerBound → ZetaQuotientFormula → CyclotomicClassNumberStatement) ∧ (RayCharacterExistence → TotallyComplexCharacterExistence → CyclotomicClassNumberStatement → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → SolubleExtensionThreePlaces p)
end ProPGrothendieck.NumberFieldCase₂.H
