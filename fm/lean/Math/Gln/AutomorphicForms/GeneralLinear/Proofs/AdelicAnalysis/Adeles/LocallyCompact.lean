import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.ResidueField

open NumberField IsDedekindDomain RamanujanSelberg Filter TopologicalSpace
open scoped RestrictedProduct

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdeleRingTopology

theorem secondCountableTopology_restrictedProduct {ι : Type} [Countable ι] (R : ι → Type) [∀ i, TopologicalSpace (R i)]
    [∀ i, SecondCountableTopology (R i)] (A : ∀ i, Set (R i)) (hA : ∀ i, IsOpen (A i)) :
    SecondCountableTopology (Πʳ i, [R i, A i]) := by
  let U : Finset ι → Set (Πʳ i, [R i, A i]) := fun S =>
    Set.range (RestrictedProduct.inclusion R A
      (show cofinite ≤ 𝓟 ((S : Set ι)ᶜ) from le_principal_iff.2 S.finite_toSet.compl_mem_cofinite))
  have hS : ∀ S : Finset ι, cofinite ≤ 𝓟 ((S : Set ι)ᶜ) := fun S =>
    le_principal_iff.2 S.finite_toSet.compl_mem_cofinite
  have hU : ∀ S, SecondCountableTopology (U S) := fun S => by
    have e := (RestrictedProduct.isOpenEmbedding_inclusion_principal hA (hS S)).isEmbedding.toHomeomorph
    have : SecondCountableTopology (Πʳ i, [R i, A i]_[𝓟 ((S : Set ι)ᶜ)]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact e.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := U)
    (fun S => (RestrictedProduct.isOpenEmbedding_inclusion_principal hA (hS S)).isOpen_range) ?_
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  have hx : {i | x i ∉ A i}.Finite := x.2
  refine ⟨hx.toFinset, ?_⟩
  refine RestrictedProduct.exists_inclusion_eq_of_eventually R A (hS _) ?_
  rw [eventually_principal]
  intro i hi
  by_contra h
  exact hi (by simpa using h)

variable (k : Type) [Field k] [NumberField k]

instance ck : Countable k := by
  have h := Algebraic.countable ℚ k
  have e : {x : k | IsAlgebraic ℚ x} = Set.univ := Set.eq_univ_of_forall fun x => Algebra.IsAlgebraic.isAlgebraic x
  rw [e] at h
  exact Set.countable_univ_iff.1 h

instance cPl : Countable (Pl k) := by
  have h0 : Countable (𝓞 k) := Function.Injective.countable (f := fun x : 𝓞 k => (x : k)) RingOfIntegers.coe_injective
  have h1 : Countable (Ideal (𝓞 k)) := by
    refine Function.Surjective.countable (f := fun s : Finset (𝓞 k) => Ideal.span (s : Set (𝓞 k))) ?_
    intro I
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
    exact ⟨s, hs⟩
  exact Function.Injective.countable (f := fun v : Pl k => v.asIdeal) fun a b h => HeightOneSpectrum.ext h

variable {k}

theorem cO (v : Pl k) : CompactSpace (v.adicCompletionIntegers k) := by
  have h1 : CompleteSpace (v.adicCompletionIntegers k) :=
    (Valued.isClosed_valuationSubring (v.adicCompletion k)).completeSpace_coe
  exact Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.2
    ⟨h1, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers k)), GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.fin_res v⟩

theorem secondCountable_adicCompletion (v : Pl k) : SecondCountableTopology (v.adicCompletion k) := by
  have : SeparableSpace (v.adicCompletion k) :=
    ⟨⟨Set.range (algebraMap k (v.adicCompletion k)), Set.countable_range _, HeightOneSpectrum.denseRange_algebraMap (K := k) v⟩⟩
  exact UniformSpace.secondCountable_of_separable _

theorem secondCountable_infinitePlace_completion (w : InfinitePlace k) : SecondCountableTopology w.Completion := by
  rcases w.isReal_or_isComplex with h | h
  · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal h).toHomeomorph.secondCountableTopology
  · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex h).toHomeomorph.secondCountableTopology

theorem hop : ∀ v : Pl k, IsOpen (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
  fun _ => Valued.isOpen_valuationSubring _

theorem lcFin : LocallyCompactSpace (FiniteAdeleRing (𝓞 k) k) := by
  have : Fact (∀ v : Pl k, IsOpen (v.adicCompletionIntegers k : Set (v.adicCompletion k))) := ⟨hop⟩
  have : ∀ v : Pl k, CompactSpace (v.adicCompletionIntegers k) := cO
  exact inferInstanceAs (LocallyCompactSpace (Πʳ v : Pl k, [v.adicCompletion k, v.adicCompletionIntegers k]))

theorem scFin : SecondCountableTopology (FiniteAdeleRing (𝓞 k) k) := by
  have : ∀ v : Pl k, SecondCountableTopology (v.adicCompletion k) := secondCountable_adicCompletion
  exact secondCountableTopology_restrictedProduct (fun v : Pl k => v.adicCompletion k) (fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) hop

theorem t2Space_finiteAdeleRing₂ : T2Space (FiniteAdeleRing (𝓞 k) k) :=
  inferInstanceAs (T2Space (Πʳ v : Pl k, [v.adicCompletion k, v.adicCompletionIntegers k]))

theorem scInf : SecondCountableTopology (InfiniteAdeleRing k) := by
  have : ∀ w : InfinitePlace k, SecondCountableTopology w.Completion := secondCountable_infinitePlace_completion
  exact inferInstanceAs (SecondCountableTopology (∀ w : InfinitePlace k, w.Completion))

theorem t2Space_infiniteAdeleRing₂ : T2Space (InfiniteAdeleRing k) :=
  inferInstanceAs (T2Space (∀ w : InfinitePlace k, w.Completion))

theorem main : GeneralLinearForms.AdelicAnalysis.AdelesLocallyCompact := by
  intro k _ _
  have := lcFin (k := k)
  have := scFin (k := k)
  have := t2Space_finiteAdeleRing₂ (k := k)
  have := scInf (k := k)
  have := t2Space_infiniteAdeleRing₂ (k := k)
  exact ⟨inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k)),
    inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k)),
    inferInstanceAs (T2Space (InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k))⟩

end GeneralLinearForms.Proofs₂.AdeleRingTopology
