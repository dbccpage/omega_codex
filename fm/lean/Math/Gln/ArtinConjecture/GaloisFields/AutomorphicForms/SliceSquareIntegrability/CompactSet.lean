import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.DyadicWeightSum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

theorem isCompact_intF (k : Fld) [NumberField k] :
    IsCompact {z : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k | ∀ v : RamanujanSelberg.Pl k, Valued.v (z v) ≤ 1} := by
  let f : (∀ v : RamanujanSelberg.Pl k, (v.adicCompletionIntegers k : Set (v.adicCompletion k))) →
      IsDedekindDomain.FiniteAdeleRing (𝓞 k) k :=
    fun z => RestrictedProduct.inclusion (R := fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
      (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) le_top
      (RestrictedProduct.homeoTop (R := fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
        (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) z)
  have hc : Continuous f :=
    (RestrictedProduct.continuous_inclusion (R := fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
      (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) le_top).comp
      (RestrictedProduct.homeoTop (R := fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
        (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k)))).continuous
  haveI : ∀ v : RamanujanSelberg.Pl k, CompactSpace (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun v => (inferInstance : CompactSpace (v.adicCompletionIntegers k))
  refine IsCompact.of_isClosed_subset (isCompact_range hc) ?_ ?_
  · have : {z : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k | ∀ v : RamanujanSelberg.Pl k, Valued.v (z v) ≤ 1} =
        ⋂ v : RamanujanSelberg.Pl k, (fun z : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k => z v) ⁻¹' {x | Valued.v x ≤ 1} := by
      ext z; simp
    rw [this]
    exact isClosed_iInter fun v => IsClosed.preimage (RestrictedProduct.continuous_eval v)
      (AddSubgroup.isClosed_of_isOpen (v.adicCompletionIntegers k).toSubring.toAddSubgroup
        (Valued.isOpen_valuationSubring _))
  · intro z hz
    exact ⟨fun v => ⟨z v, hz v⟩, rfl⟩

theorem isCompact_closedBall_complexCompletion (k : Fld) [NumberField k] [IsCMField k] (w : InfinitePlace k) (c : ℝ) :
    IsCompact {x : w.Completion |
      ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) x‖ ≤ c} := by
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) with he
  have hiso : Isometry (e : w.Completion → ℂ) := by
    have : (e : w.Completion → ℂ) = InfinitePlace.Completion.extensionEmbedding w := funext fun x => rfl
    rw [this]; exact InfinitePlace.Completion.isometry_extensionEmbedding (v := w)
  have hsymm : Continuous (e.symm : ℂ → w.Completion) := by
    refine Isometry.continuous (Isometry.of_dist_eq fun x y => ?_)
    rw [← hiso.dist_eq, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have : {x : w.Completion | ‖e x‖ ≤ c} = e.symm '' Metric.closedBall 0 c := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h; exact ⟨e x, h, RingEquiv.symm_apply_apply e x⟩
    · rintro ⟨y, hy, rfl⟩; rw [RingEquiv.apply_symm_apply]; exact hy
  rw [this]
  exact (isCompact_closedBall 0 c).image hsymm

def BoundedIntegralAdeles (k : Fld) [NumberField k] [IsCMField k] (c : ℝ) : Set (RamanujanSelberg.Ad k) :=
  {a | (∀ w : InfinitePlace k, ‖infinitePlaceComponentHom w a‖ ≤ c) ∧ ∀ v : RamanujanSelberg.Pl k, Valued.v (finitePlaceComponentHom v a) ≤ 1}

theorem isCompact_Cl (k : Fld) [NumberField k] [IsCMField k] (c : ℝ) : IsCompact (BoundedIntegralAdeles k c) := by
  have h1 : IsCompact (Set.pi Set.univ fun w : InfinitePlace k =>
      {x : w.Completion | ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) x‖ ≤ c}) :=
    isCompact_univ_pi fun w => isCompact_closedBall_complexCompletion k w c
  have h2 := isCompact_intF k
  have h3 := h1.prod h2
  have e : BoundedIntegralAdeles k c = ((Set.pi Set.univ fun w : InfinitePlace k =>
      {x : w.Completion | ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) x‖ ≤ c}) ×ˢ
      {z : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k | ∀ v : RamanujanSelberg.Pl k, Valued.v (z v) ≤ 1} :
        Set (InfiniteAdeleRing k × IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) := by
    ext a
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun w _ => h1 w, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun w => h1 w (Set.mem_univ w), h2⟩
  rw [e]
  exact h3

def CompactEntrySet (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (c : ℝ) : Set (RamanujanSelberg.G k r) :=
  {y | ∀ i j, y.val i j ∈ BoundedIntegralAdeles k c ∧ (y⁻¹).val i j ∈ BoundedIntegralAdeles k c}

theorem isCompact_compactEntrySet (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (c : ℝ) : IsCompact (CompactEntrySet k r c) := by
  set Q : Set (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := {A | ∀ i j, A i j ∈ BoundedIntegralAdeles k c} with hQdef
  have hQ : IsCompact Q := by
    have : Q = Set.pi Set.univ fun _ : Fin r => Set.pi Set.univ fun _ : Fin r => BoundedIntegralAdeles k c := by
      ext A
      simp only [hQdef, Set.mem_ofPred_eq]
      constructor
      · intro h i _ j _; exact h i j
      · intro h i j; exact h i (Set.mem_univ i) j (Set.mem_univ j)
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Cl k c
  have hC : IsCompact (Q ×ˢ (MulOpposite.op '' Q)) := hQ.prod (hQ.image MulOpposite.continuous_op)
  have he : CompactEntrySet k r c = Units.embedProduct (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⁻¹' (Q ×ˢ (MulOpposite.op '' Q)) := by
    ext y
    simp only [CompactEntrySet, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, Set.mem_image, hQdef, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨fun i j => (h i j).1, ⟨_, fun i j => (h i j).2, rfl⟩⟩
    · rintro ⟨h1, ⟨B, hB, hBe⟩⟩ i j
      refine ⟨h1 i j, ?_⟩
      have := MulOpposite.op_injective hBe
      rw [← this]; exact hB i j
  rw [he]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hC
end ArtinGaloisProofs.SliceL2Bound
