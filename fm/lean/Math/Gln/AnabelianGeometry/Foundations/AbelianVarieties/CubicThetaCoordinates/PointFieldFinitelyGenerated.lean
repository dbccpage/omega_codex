import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFixed
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.FiniteGeneration
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians IntermediateField

theorem generic_place_anti {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (hLL : L ≤ L') (V : C.CurvePlace₂) (h : C.IsGenericPointOver L' V) : C.IsGenericPointOver L V := by
  intro f hf hnc hfa
  obtain ⟨hfV, a, ha, hv⟩ := hfa
  have hf' : f ∈ C.FunctionSubfieldOver L' :=
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hLL)) hf
  by_cases hc : f ∈ algebraMap Ω C.F '' (L' : Set Ω)
  · obtain ⟨c, -, rfl⟩ := hc
    have hca : c ≠ a := fun e => hnc ⟨c, e ▸ ha, rfl⟩
    rw [← map_sub, ExpansionUnderAutomorphism.val_const (C := C) V (sub_ne_zero.2 hca)] at hv
    exact lt_irrefl _ hv
  · exact h f hf' hc ⟨hfV, a, hLL ha, hv⟩

theorem pointField_fg_of_generic {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hMd0 : C.IsCurveModel) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) :
    (⊤ : IntermediateField k ↥(adjoin k (C.ptF (k0 K k Ω) P : Set Ω))).FG := by
  set E := adjoin k (C.ptF (k0 K k Ω) P : Set Ω) with hEdef
  have hF := hMd0.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hGp, -, -, htr⟩ := (genericValuesStatement_holds p K k Ω hp hU C hMd0 (k0 K k Ω)).2 P
  obtain ⟨t, ht0, htnc⟩ := PadicSections.G.GenericPointNonconstant.nonconst hMd0
  have htL : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl ht0)
  have hPsub := hGp.1 hP
  have htP : t ∈ P.1 := hPsub t htL
  obtain ⟨htrans, -⟩ := htr t htL htP htnc
  set x := C.vl P t with hx
  have htk0 : Transcendental (k0 K k Ω) x := htrans.1 hP
  have hLD := placeDivisorFirstStatement_holds p K k Ω hp hU C hMd0 (k0 K k Ω)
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
      have h1 : c i ∈ A.map E.val := by rw [hAmap]; exact PadicSections.G.GenericPointFieldFiniteGeneration.mem_k (hcA i)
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

theorem exists_finset_pointField_le_adjoin {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hMd0 : C.IsCurveModel) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) :
    ∃ s : Finset Ω, (∀ a ∈ s, a ∈ C.ptF (k0 K k Ω) P) ∧
      C.ptF (k0 K k Ω) P ≤ adjoin K ((k0 K k Ω : Set Ω) ∪ (s : Set Ω)) := by
  set E := adjoin k (C.ptF (k0 K k Ω) P : Set Ω) with hEdef
  obtain ⟨s', hs'⟩ := pointField_fg_of_generic hp hU C hMd0 P hP
  let Lk : IntermediateField k Ω := Subfield.toIntermediateField (C.ptF (k0 K k Ω) P).toSubfield
    (fun c => subset_adjoin K _ (Or.inl ⟨c, rfl⟩))
  have hE : ∀ a ∈ E, a ∈ C.ptF (k0 K k Ω) P := fun a ha =>
    ((adjoin_le_iff.2 (fun y hy => hy)) : E ≤ Lk) ha
  refine ⟨s'.image (fun y : E => (y : Ω)), ?_, ?_⟩
  · intro a ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ha
    exact hE _ y.2
  · intro a ha
    have haE : a ∈ E := subset_adjoin k _ ha
    have h1 : (⟨a, haE⟩ : E) ∈ adjoin k (s' : Set E) := by rw [hs']; trivial
    have h2 : a ∈ (adjoin k (s' : Set E)).map E.val := ⟨_, h1, rfl⟩
    rw [adjoin_map] at h2
    let M : IntermediateField k Ω := Subfield.toIntermediateField
      (adjoin K ((k0 K k Ω : Set Ω) ∪ ((s'.image (fun y : E => (y : Ω)) : Finset Ω) : Set Ω))).toSubfield
      (fun c => subset_adjoin K _ (Or.inl ⟨c, rfl⟩))
    have h3 : adjoin k (E.val '' (s' : Set E)) ≤ M := by
      rw [adjoin_le_iff]
      rintro _ ⟨y, hy, rfl⟩
      exact subset_adjoin K _ (Or.inr (by simp only [Finset.coe_image]; exact ⟨y, hy, rfl⟩))
    exact h3 h2

end PadicSections.G.Mv
