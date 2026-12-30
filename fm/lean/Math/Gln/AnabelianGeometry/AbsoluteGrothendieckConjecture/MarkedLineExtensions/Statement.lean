import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Defs

namespace AbsoluteGrothendieck.LocalLinesDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.ConfigurationProductFibres AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

def MarkedExtensionProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (n : ℕ) (x : Fin n → E), 3 ≤ n →
    Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → Mark pr x
def MarkedClassesExistUnique : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E), Eps ε → Mark pr x →
    (∃ d : Fin (m + 2) → Fin (m + 2) → Hat k, Dcl pr ε x d) ∧
    ∀ d d' : Fin (m + 2) → Fin (m + 2) → Hat k, Dcl pr ε x d → Dcl pr ε x d' →
      (∀ i j : Fin (m + 2), i < j → ∀ M : ℕ+, ∃ z : kˣ, (d' i j).1 M = (d i j).1 M * z ^ (M : ℕ)) ∧
      IsImageOfUnit (d 0 1) 1
def EigenbasisWeightCount : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) (M : ℕ+) (h : ℕ)
    (j i l : Fin (m + 2)) (d : Hat k), Eps ε → Mark pr x → Function.Injective y → Line pr ε x K y M (h : ZMod M) →
    i ≠ j → l ≠ j → Cls pr ε x j i l d →
    ∃ z : K, z ≠ 0 ∧ algebraMap k K (d.1 M : k) = ((y i - y j) / (y l - y j)) ^ h * z ^ (M : ℕ)
def LevelStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K),
    Eps ε → Mark pr x → Full pr ε x K y → ∀ M : ℕ+, Line pr ε x K y M 1
def CompletionIsImmediate : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)),
    Imm v (v.adicCompletion k) (Valued.v : Valuation (v.adicCompletion k) (WithZero (Multiplicative ℤ)))
def LinesAtDensityOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (d : Fin (m + 2) → Fin (m + 2) → Hat k)
    (P : Set (HeightOneSpectrum (𝓞 k))), IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Mark pr x → Dcl pr ε x d →
    (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (w : Valuation K (WithZero (Multiplicative ℤ))) (y : Fin (m + 2) → K),
      Good pr ε x v K w y) →
    ∃ p : Fin (m + 2) → k, p 0 = 0 ∧ p 1 = 1 ∧ Function.Injective p ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = p j - p i ∧ IsImageOfUnit (d i j) u) ∧
      (∀ (v : HeightOneSpectrum (𝓞 k)) (K : Type) [Field K] [Algebra k K] (w : Valuation K (WithZero (Multiplicative ℤ)))
        (y : Fin (m + 2) → K), Good pr ε x v K w y →
        (∀ i j : Fin (m + 2), i < j → v.valuation k (p j - p i) = 1) →
        ∀ j : Fin (m + 2), w (uu y 0 j - algebraMap k K (p j)) < 1) ∧
      ∀ (v : HeightOneSpectrum (𝓞 k)) (K : Type) [Field K] [Algebra k K] (w : Valuation K (WithZero (Multiplicative ℤ)))
        (y : Fin (m + 2) → K), Imm v K w → Function.Injective y → (∀ M : ℕ+, Line pr ε x K y M 1) →
        ∀ j : Fin (m + 2), uu y 0 j = algebraMap k K (p j)
def DensityOneLinesFirstHalf : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k))),
    IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    (∃ d : Fin (m + 2) → Fin (m + 2) → Hat k, Dcl pr ε x d) ∧
    ∀ d : Fin (m + 2) → Fin (m + 2) → Hat k, Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) →
    NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ y : Fin (m + 2) → v.adicCompletion k, Function.Injective y ∧ Full pr ε x (v.adicCompletion k) y) →
    ∃ p : Fin (m + 2) → k, p 0 = 0 ∧ p 1 = 1 ∧ Function.Injective p ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = p j - p i ∧ IsImageOfUnit (d i j) u) ∧
      ∀ (v : HeightOneSpectrum (𝓞 k)) (y : Fin (m + 2) → v.adicCompletion k), Function.Injective y →
        Full pr ε x (v.adicCompletion k) y → ∀ j : Fin (m + 2), uu y 0 j = algebraMap k (v.adicCompletion k) (p j)

end
end AbsoluteGrothendieck.LocalLinesDensityOne
