import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.OrbitRepresentatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FineTriangulationFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem countable_field : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

theorem countable_gl : Countable (GL (Fin N) K) := by
  have := countable_field (K := K)
  have : Countable (Fin N → Fin N → K) := inferInstance
  exact Function.Injective.countable (f := fun g : GL (Fin N) K => fun i j => (g : Matrix (Fin N) (Fin N) K) i j)
    fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)

def lin (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) : (Fin d → ℝ) →ₗ[ℝ] X.H := Fintype.linearCombination ℝ fun j => (σ j).1

theorem lin_apply (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) (t : Fin d → ℝ) :
    lin X σ t = ∑ j, t j • (σ j).1 := by
  simp [lin, Fintype.linearCombination_apply]

theorem lin_inj (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {σ : Fin (Fintype.card X.ι) → X.Z}
    (h : X.orient o σ ≠ 0) : LinearMap.ker (lin X σ) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro t ht
  have hd : (Matrix.of fun i j : Fin (Fintype.card X.ι) => (σ j).1 (o i).1 (o i).2.1 (o i).2.2).det ≠ 0 := by
    intro h0; apply h; simp [Setup.orient, h0]
  apply Matrix.eq_zero_of_mulVec_eq_zero hd
  funext i
  have := congrFun (congrFun (congrFun (congrArg (fun y : X.H => y) ht) (o i).1) (o i).2.1) (o i).2.2
  rw [lin_apply] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem frontier_sub (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {σ : Fin (Fintype.card X.ι) → X.Z}
    (h : X.orient o σ ≠ 0) :
    closure (X.openSimplexCone σ) \ X.openSimplexCone σ ⊆ ⋃ i, ((LinearMap.ker (LinearMap.proj i : (Fin (Fintype.card X.ι) → ℝ) →ₗ[ℝ] ℝ)).map
      (lin X σ) : Set X.H) := by
  have hemb := LinearMap.isClosedEmbedding_of_injective (lin_inj X o h)
  have hC : IsClosed ((lin X σ) '' Set.Ici 0) := hemb.isClosedMap _ isClosed_Ici
  have hsub : X.openSimplexCone σ ⊆ (lin X σ) '' Set.Ici 0 := by
    rintro y ⟨t, ht, rfl⟩
    exact ⟨t, fun j => (ht j).le, lin_apply X σ t⟩
  rintro y ⟨hy, hn⟩
  obtain ⟨t, ht, rfl⟩ := closure_minimal hsub hC hy
  have : ∃ i, t i = 0 := by
    by_contra hc
    push Not at hc
    exact hn ⟨t, fun j => lt_of_le_of_ne (ht j) (hc j).symm, lin_apply X σ t⟩
  obtain ⟨i, hi⟩ := this
  exact Set.mem_iUnion.2 ⟨i, t, by simpa using hi, rfl⟩

theorem frontier_null (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {σ : Fin (Fintype.card X.ι) → X.Z}
    (h : X.orient o σ ≠ 0) : (volume : Measure X.H) (closure (X.openSimplexCone σ) \ X.openSimplexCone σ) = 0 := by
  refine measure_mono_null (frontier_sub X o h) (measure_iUnion_null fun i => ?_)
  have h1 : (volume : Measure (Fin N → ℝ)).IsAddHaarMeasure := inferInstance
  have h2 : (volume : Measure (Fin N → Fin N → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have h3 : (volume : Measure X.H).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  apply Measure.addHaar_submodule
  intro htop
  have hmem : (σ i).1 ∈ ((LinearMap.ker (LinearMap.proj i : (Fin (Fintype.card X.ι) → ℝ) →ₗ[ℝ] ℝ)).map
      (lin X σ)) := by rw [htop]; trivial
  obtain ⟨t, ht, he⟩ := hmem
  have h1 : lin X σ (Pi.single i 1) = (σ i).1 := by
    rw [lin_apply]; simp [Pi.single_apply]
  have := LinearMap.ker_eq_bot.1 (lin_inj X o h) (he.trans h1.symm)
  have h2 : t i = 0 := ht
  rw [this] at h2
  simp at h2

theorem null_bad (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (T' : Set (Fin (Fintype.card X.ι) → X.Z))
    (hc : T'.Countable) (h : ∀ σ ∈ T', X.orient o σ ≠ 0) :
    X.μ {z | ∃ σ ∈ T', z.1 ∈ closure (X.openSimplexCone σ) \ X.openSimplexCone σ ∧ z.2 = X.tag σ} = 0 := by
  refine measure_mono_null (t := ⋃ σ ∈ T', (closure (X.openSimplexCone σ) \ X.openSimplexCone σ) ×ˢ {X.tag σ}) ?_
    ((measure_biUnion_null_iff hc).2 fun σ hσ => ?_)
  · rintro z ⟨σ, hσ, h1, h2⟩
    exact Set.mem_biUnion hσ ⟨h1, h2⟩
  · unfold Setup.μ
    haveI : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
    haveI : MeasurableSingletonClass (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    refine nonpos_iff_eq_zero.1 ((Measure.prod_prod_le _ _).trans (le_of_eq ?_))
    rw [frontier_null X o (h σ hσ), zero_mul]

theorem orb_countable (X : Setup K N) {d : ℕ} (R : Finset (Fin d → X.Z)) : (orb X R).Countable := by
  have := countable_gl (K := K) (N := N)
  have : orb X R = ⋃ ρ ∈ (R : Set (Fin d → X.Z)), Set.range fun g => tr X g ρ := by
    ext σ; simp only [orb, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨g, ρ, hρ, rfl⟩; exact ⟨ρ, hρ, g, rfl⟩
    · rintro ⟨ρ, hρ, g, rfl⟩; exact ⟨g, ρ, hρ, rfl⟩
  rw [this]
  exact R.countable_toSet.biUnion fun ρ _ => Set.countable_range _

end ArtinGaloisProofs.FineTriangulationFan
