import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.GenericPointFunctionField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.DependenceOfValues
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.PrescribedValue

noncomputable section

open Classical Polynomial

namespace PadicSections.G.GenericPointFieldFiniteGeneration

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem mem_k {x c : Ω} (h : c ∈ adjoin (k0 K k Ω) {x}) : c ∈ adjoin k {x} := by
  have e : (adjoin (k0 K k Ω) {x}).toSubfield = (adjoin k {x}).toSubfield := by
    rw [adjoin_toSubfield, adjoin_toSubfield, PadicSections.G.GenericPointNonconstant.range_k0]
  have h' : c ∈ (adjoin (k0 K k Ω) {x}).toSubfield := h
  rw [e] at h'
  exact h'

theorem genericPointFieldFG_of : PadicSections.G.GenericPointNonconstant.GenericPointFieldFG := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hMd P hP
  set E := adjoin k (C.ptF (k0 K k Ω) P : Set Ω) with hEdef
  have hF := hMd.1.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hGp, -, -, htr⟩ := (genericValuesStatement_holds p K k Ω hp hU C hMd.1 (k0 K k Ω)).2 P
  obtain ⟨t, ht0, htnc⟩ := PadicSections.G.GenericPointNonconstant.nonconst hMd.1
  have htL : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl ht0)
  have hPsub := hGp.1 hP
  have htP : t ∈ P.1 := hPsub t htL
  obtain ⟨htrans, -⟩ := htr t htL htP htnc
  set x := C.vl P t with hx
  have htk0 : Transcendental (k0 K k Ω) x := htrans.1 hP
  have hLD := placeDivisorFirstStatement_holds p K k Ω hp hU C hMd.1 (k0 K k Ω)
  obtain ⟨N, hN⟩ := PadicSections.G.DependentValues.dep_vals C hF hΩ (k0 K k Ω) hLD P hPsub htL htnc htk0
  have hxE : x ∈ E := subset_adjoin k _ (subset_adjoin K _ (Or.inr ⟨t, htL, htP, rfl⟩))
  set xE : E := ⟨x, hxE⟩
  set A := adjoin k ({xE} : Set E) with hA
  let Lk : IntermediateField k Ω := Subfield.toIntermediateField (C.ptF (k0 K k Ω) P).toSubfield
    (fun c => subset_adjoin K _ (Or.inl ⟨c, rfl⟩))
  have hE : ∀ a ∈ E, a ∈ C.ptF (k0 K k Ω) P := fun a ha =>
    ((adjoin_le_iff.2 (fun y hy => hy)) : E ≤ Lk) ha
  have hAmap : A.map E.val = adjoin k {x} := by
    rw [hA, adjoin_map, Set.image_singleton]; rfl
  have hrank : Module.rank A E ≤ N := by
    refine rank_le fun s hs => ?_
    by_contra hlt
    push Not at hlt
    have hf : ∀ i : s, ∃ f ∈ C.FunctionSubfieldOver (k0 K k Ω), C.vl P f = ((i : E) : Ω) := fun i =>
      C.exists_placeValue_eq_of_mem_pointField hF hΩ (k0 K k Ω) P hP (hE _ (i : E).2)
    choose f hfL hfv using hf
    obtain ⟨c, hcA, ⟨i0, hi0⟩, hsum⟩ := hN s f hfL (by rw [Fintype.card_coe]; exact hlt)
    have hc' : ∀ i, ∃ a : A, ((a : E) : Ω) = c i := by
      intro i
      have h1 : c i ∈ A.map E.val := by rw [hAmap]; exact mem_k (hcA i)
      obtain ⟨a, ha, hae⟩ := (mem_map _).1 h1
      exact ⟨⟨a, ha⟩, hae⟩
    choose c' hc'v using hc'
    have hzero : ∑ i : s, c' i • (i : E) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfv i, ← hc'v i]
      rfl
    have := (Fintype.linearIndependent_iff.1 hs) c' hzero i0
    apply hi0
    rw [← hc'v i0, this]
    rfl
  have : Module.Free A E := Module.Free.of_divisionRing A E
  have hfin : Module.Finite A E :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  let b := Module.finBasis A E
  refine ⟨insert xE (Finset.univ.image b), ?_⟩
  rw [eq_top_iff]
  intro e _
  set S := adjoin k ((insert xE (Finset.univ.image b) : Finset E) : Set E)
  have hAS : A ≤ S := adjoin_le_iff.2 (by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact subset_adjoin k _ (by simp))
  have hbS : ∀ i, b i ∈ S := fun i => subset_adjoin k _ (by simp)
  rw [← b.sum_repr e]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hAS (b.repr e i).2) (hbS i)

end PadicSections.G.GenericPointFieldFiniteGeneration
