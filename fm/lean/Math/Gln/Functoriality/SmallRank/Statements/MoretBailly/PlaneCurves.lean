import Mathlib

open NumberField IsDedekindDomain Polynomial

namespace MoretBaillyTheorem

noncomputable def ev {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]
    (Φ : Polynomial (Polynomial K)) (a b : L) : L :=
  Polynomial.eval a (Polynomial.eval (Polynomial.C b)
    (Φ.map (Polynomial.mapRingHom (algebraMap K L))))

def Good {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] [TopologicalSpace L]
    (Φ : Polynomial (Polynomial K)) (U : Set (L × L)) : Prop :=
  IsOpen U ∧ ∃ p ∈ U, ev L Φ p.1 p.2 = 0 ∧ ev L (Polynomial.derivative Φ) p.1 p.2 ≠ 0

def MoretBaillyPlaneCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K))) (T : Set (InfinitePlace K))
    (Φ : Polynomial (Polynomial K))
    (U : ∀ v : HeightOneSpectrum (RingOfIntegers K),
      Set (v.adicCompletion K × v.adicCompletion K))
    (V : ∀ v : InfinitePlace K, Set (v.Completion × v.Completion)),
    (∀ v ∈ T, v.IsReal) →
    Φ.Monic →
    Irreducible (Φ.map (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K)))) →
    (∀ v ∈ S, Good (v.adicCompletion K) Φ (U v)) →
    (∀ v ∈ T, Good v.Completion Φ (V v)) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : IsGalois K K') (a b : K'),
      ev K' Φ a b = 0 ∧
      (∀ v ∈ S, ∀ w : HeightOneSpectrum (RingOfIntegers K'),
        w.asIdeal.comap (algebraMap (RingOfIntegers K) (RingOfIntegers K')) = v.asIdeal →
        ∃ σ : K' →ₐ[K] v.adicCompletion K,
          (∀ x : RingOfIntegers K', x ∈ w.asIdeal ↔ Valued.v (σ (x : K')) < 1) ∧
          (σ a, σ b) ∈ U v) ∧
      (∀ v ∈ T, ∀ w : InfinitePlace K', w.comap (algebraMap K K') = v →
        w.IsReal ∧ ∃ σ : K' →ₐ[K] v.Completion,
          (∀ x : K', ‖σ x‖ = w x) ∧ (σ a, σ b) ∈ V v)

end MoretBaillyTheorem
