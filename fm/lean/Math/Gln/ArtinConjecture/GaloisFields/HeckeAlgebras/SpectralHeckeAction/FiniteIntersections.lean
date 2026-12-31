import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.FibreFamily
set_option autoImplicit false
open MeasureTheory Filter MeasurableSpace
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyHeckeAction

section gen
variable {X : Type} [MeasurableSpace X]

def FiniteInterSets (S : Set (Set X)) : Set (Set X) := (fun T => ⋂₀ T) '' {T | T.Finite ∧ T ⊆ S}

theorem finiteInterSets_countable {S : Set (Set X)} (hS : S.Countable) : (FiniteInterSets S).Countable :=
  (Set.countable_setOf_finite_subset hS).image _

theorem ae_zero_of_setInt {ν : Measure X} [IsFiniteMeasure ν] {S : Set (Set X)}
    (hgen : generateFrom S = ‹MeasurableSpace X›) {f : X → ℂ} (hf : Integrable f ν)
    (h : ∀ u ∈ FiniteInterSets S, ∫ x in u, f x ∂ν = 0) : f =ᵐ[ν] 0 := by
  have hSm : ∀ s ∈ S, MeasurableSet s := fun s hs => hgen ▸ measurableSet_generateFrom hs
  have hCm : ∀ u ∈ FiniteInterSets S, MeasurableSet u := by
    rintro _ ⟨T, ⟨hT, hTS⟩, rfl⟩
    exact MeasurableSet.sInter hT.countable fun t ht => hSm t (hTS ht)
  have heq : ‹MeasurableSpace X› = generateFrom (FiniteInterSets S) := by
    refine le_antisymm ?_ (generateFrom_le hCm)
    calc ‹MeasurableSpace X› = generateFrom S := hgen.symm
      _ ≤ generateFrom (FiniteInterSets S) := generateFrom_mono fun s hs =>
          ⟨{s}, ⟨Set.finite_singleton s, Set.singleton_subset_iff.2 hs⟩, Set.sInter_singleton s⟩
  have hpi : IsPiSystem (FiniteInterSets S) := by
    rintro _ ⟨T1, ⟨h1, h1S⟩, rfl⟩ _ ⟨T2, ⟨h2, h2S⟩, rfl⟩ -
    exact ⟨T1 ∪ T2, ⟨h1.union h2, Set.union_subset h1S h2S⟩, Set.sInter_union T1 T2⟩
  have huniv : ∫ x, f x ∂ν = 0 := by
    have := h Set.univ ⟨∅, ⟨Set.finite_empty, Set.empty_subset _⟩, Set.sInter_empty⟩
    rwa [Measure.restrict_univ] at this
  have key : ∀ t (ht : MeasurableSet t), ∫ x in t, f x ∂ν = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun t _ => ∫ x in t, f x ∂ν = 0) heq hpi ?_ ?_ ?_ ?_
    · simp
    · intro t ht; exact h t ht
    · intro t htm ht
      have := integral_add_compl htm hf
      rw [ht, zero_add, huniv] at this; exact this
    · intro g hd hgm hg
      rw [integral_iUnion hgm hd hf.integrableOn]
      simp [hg]
  exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => hf.integrableOn)
    (fun s hs _ => key s hs)

theorem ae_zero_cg [CountablyGenerated X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℂ} (hf : Integrable f ν)
    (h : ∀ u ∈ FiniteInterSets (countableGeneratingSet X), ∫ x in u, f x ∂ν = 0) : f =ᵐ[ν] 0 :=
  ae_zero_of_setInt generateFrom_countableGeneratingSet hf h

theorem measurableSet_of_mem_finiteInterSets [CountablyGenerated X] {u : Set X} (hu : u ∈ FiniteInterSets (countableGeneratingSet X)) : MeasurableSet u := by
  obtain ⟨T, ⟨hT, hTS⟩, rfl⟩ := hu
  exact MeasurableSet.sInter hT.countable fun t ht => measurableSet_countableGeneratingSet (hTS ht)

end gen

theorem ae_mul_right {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulRightInvariant] {P : G → Prop} (h : ∀ᵐ g ∂μ, P g) (a : G) : ∀ᵐ g ∂μ, P (g * a) :=
  (measurePreserving_mul_right μ a).quasiMeasurePreserving.ae h

end ArtinGaloisProofs.FamilyHeckeAction
