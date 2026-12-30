import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat IsImageOfUnit Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Pre0 IsCyclotomicMarking Dcl Ine Geo uu)
noncomputable section

def CanI (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] (ζ : ℕ+ → Ω)
    (ν : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ O : ValuationSubring Ω, (∀ c : K, algebraMap K Ω c ∈ O) ∧
  algebraMap (RatFunc K) Ω RatFunc.X ∉ O ∧ Ine K O ν ∧
  ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ M * r

section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsMarkedMapWithInfinity (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K]
    (y : Fin (m + 2) → K) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra (RatFunc K) Ω) (_ : IsScalarTower K (RatFunc K) Ω)
    (_ : IsAlgClosure (RatFunc K) Ω) (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E), IsEmbeddingOverBase K ι ∧ Continuous π ∧
    (∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb k), ι (pr (π γ) z) = γ (ι z)) ∧
    (∀ γ : Ω ≃ₐ[RatFunc K] Ω, Out K y γ → π γ = 1) ∧
    (∀ c : Fin (m + 2), ∃ (ν : Ω ≃ₐ[RatFunc K] Ω), ∃ f ∈ pr.ker,
      Can K (fun M : ℕ+ => ι (ε M)) (algebraMap K Ω (y c)) ν ∧ π ν = f * x c.castSucc * f⁻¹) ∧
    ∃ (ν : Ω ≃ₐ[RatFunc K] Ω), ∃ f ∈ pr.ker,
      CanI K (fun M : ℕ+ => ι (ε M)) ν ∧ π ν = f * x (Fin.last (m + 2)) * f⁻¹
def IsLineGroupMarkedAtInfinity (l : ℕ) (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E) (p : Fin (m + 2) → k)
    {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] (ι : Kb k →+* Ω) : Prop :=
  ∃ (_ : (ProLResidual l pr.ker).Normal) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E ⧸ ProLResidual l pr.ker),
    Continuous π ∧ Function.Surjective π ∧
    (∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (e : E), π γ = (e : E ⧸ ProLResidual l pr.ker) → ∀ z : Kb k, ι (pr e z) = γ (ι z)) ∧
    (∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ InL l k p γ) ∧
    (∀ c : Fin (m + 2), (∃ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω (p c)) ν) ∧
      ∀ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω (p c)) ν →
        ∃ f ∈ pr.ker, π ν = ((f * x c.castSucc * f⁻¹ : E) : E ⧸ ProLResidual l pr.ker)) ∧
    (∃ ν : Ω ≃ₐ[RatFunc k] Ω, CanI k (fun M : ℕ+ => ι (ε M)) ν) ∧
    ∀ ν : Ω ≃ₐ[RatFunc k] Ω, CanI k (fun M : ℕ+ => ι (ε M)) ν →
      ∃ f ∈ pr.ker, π ν = ((f * x (Fin.last (m + 2)) * f⁻¹ : E) : E ⧸ ProLResidual l pr.ker)
end

def GlobalLineOfDensityOneAllMarks : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (P : Set (HeightOneSpectrum (𝓞 k))) (d : Fin (m + 2) → Fin (m + 2) → Hat k),
    IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x →
    Dcl pr ε x d → (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ y : Fin (m + 2) → v.adicCompletion k, Function.Injective y ∧ IsMarkedMapWithInfinity pr ε x (v.adicCompletion k) y) →
    ∃ p : Fin (m + 2) → k, p 0 = 0 ∧ p 1 = 1 ∧ Function.Injective p ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = p j - p i ∧ IsImageOfUnit (d i j) u) ∧
      ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι → IsLineGroupMarkedAtInfinity l pr ε x p ι
def GeneratorsAtInfinityConjugate : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ζ : ℕ+ → Ω),
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    ∀ ν ν' : Ω ≃ₐ[RatFunc K] Ω, CanI K ζ ν → CanI K ζ ν' → ∃ g ∈ Geo K Ω, ν' = g * ν * g⁻¹
def ConstantExtensionAtInfinity : Prop := ∀ (k : Type) [Field k] [NumberField k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (K : Type) [Field K] [Algebra k K] (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω'] [IsScalarTower K (RatFunc K) Ω']
    [IsAlgClosure (RatFunc K) Ω'] (ι' : Kb k →+* Ω')
    (E : Type) [Group E] [TopologicalSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ) (z : Fin (m + 2) → pr.ker)
    (p : Fin (m + 2) → k) (y : Fin (m + 2) → K) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), Eps ε → IsEmbeddingOverBase k ι → IsEmbeddingOverBase K ι' →
    Function.Injective y → (∀ j : Fin (m + 2), uu y 0 j = algebraMap k K (p j)) → IsMarkedMap pr ε z k p ι π →
    ∃ π' : (Ω' ≃ₐ[RatFunc K] Ω') →* E, IsMarkedMap pr ε z K y ι' π' ∧
      ∀ ν' : Ω' ≃ₐ[RatFunc K] Ω', CanI K (fun M : ℕ+ => ι' (ε M)) ν' →
        ∃ ν : Ω ≃ₐ[RatFunc k] Ω, CanI k (fun M : ℕ+ => ι (ε M)) ν ∧ π' ν' = π ν

end
end AbsoluteGrothendieck.GenusZeroProLGluing
