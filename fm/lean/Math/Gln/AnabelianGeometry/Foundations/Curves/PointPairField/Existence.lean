import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointPairField.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PointPairField.Evaluation
import Gln.AnabelianGeometry.Foundations.FieldTheory.Subfields.AlgebraicMonotone
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.FiniteOrbitAlgebraic
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.GenericPointFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.LimitField.PlaceRestriction

noncomputable section

open Classical

namespace PadicSections.G.PointPairFieldExistence

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.PointPairField IntermediateField

theorem existsPointPairField_of : ExistsPointPairField := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e
    j' e' hMd hMd' hJd hJd' hFk hFk' hL hL' P hP Q O hO hQ
  have hF := hMd.1.1
  have hF' := hMd'.1.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hcl := (c0_of p K k Ω hp hU).1
  obtain ⟨hGp, -, -, htr⟩ := (genericValuesStatement_holds p K k Ω hp hU C hMd.1 (k0 K k Ω)).2 P
  have hjP : ∀ f, j f ∈ P.1 := fun f => hGp.1 hP (j f) (by rw [hL.2.2.1]; exact ⟨f, rfl⟩)
  have hjQ : ∀ f, j' f ∈ Q.1 := PadicSections.G.EvaluationAtPoint.mem_of_not_pt C' j' e' hL' Q hQ
  set evP := PadicSections.G.EvaluationAtPoint.ev C j P hF hΩ hL.1 hjP with hevP
  set evQ := PadicSections.G.EvaluationAtPoint.ev C' j' Q hF' hΩ hL'.1 hjQ with hevQ
  set E : IntermediateField k Ω := adjoin k (Set.range evP ∪ Set.range evQ) with hE
  have hPE : ∀ f, evP f ∈ E := fun f => subset_adjoin k _ (Or.inl ⟨f, rfl⟩)
  have hQE : ∀ f, evQ f ∈ E := fun f => subset_adjoin k _ (Or.inr ⟨f, rfl⟩)
  let a : Fk →ₐ[k] E :=
    { toFun := fun f => ⟨evP f, hPE f⟩
      map_one' := Subtype.ext (map_one evP)
      map_mul' := fun x y => Subtype.ext (map_mul evP x y)
      map_zero' := Subtype.ext (map_zero evP)
      map_add' := fun x y => Subtype.ext (map_add evP x y)
      commutes' := fun c => Subtype.ext (evP.commutes c) }
  let b : Fk' →ₐ[k] E :=
    { toFun := fun f => ⟨evQ f, hQE f⟩
      map_one' := Subtype.ext (map_one evQ)
      map_mul' := fun x y => Subtype.ext (map_mul evQ x y)
      map_zero' := Subtype.ext (map_zero evQ)
      map_add' := fun x y => Subtype.ext (map_add evQ x y)
      commutes' := fun c => Subtype.ext (evQ.commutes c) }
  obtain ⟨t, ht0, htnc⟩ := PadicSections.G.GenericPointNonconstant.nonconst hMd.1
  have htL : t ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl ht0)
  have htP : t ∈ P.1 := hGp.1 hP t htL
  obtain ⟨htrans, halgP⟩ := htr t htL htP htnc
  obtain ⟨t', ht'⟩ : t ∈ j.fieldRange := by rw [← hL.2.2.1]; exact htL
  set x := evP t' with hxdef
  have hx : x = C.vl P t := by rw [hxdef, ← ht']; rfl
  have htk : Transcendental k x := fun h0 => (htrans.1 hP) (by rw [← hx]; exact PadicSections.G.GenericPointNonconstant.alg_k0 h0)
  set M : IntermediateField k Ω := adjoin k {x} with hM
  have hpt : ∀ c ∈ C.ptF (k0 K k Ω) P, IsAlgebraic M c := fun c hc =>
    PadicSections.G.GenericPointNonconstant.alg_k (K := K) (by rw [hx]; exact halgP c hc)
  have hPalg : ∀ f, IsAlgebraic M (evP f) := fun f =>
    hpt _ (subset_adjoin K _ (Or.inr ⟨j f, by rw [hL.2.2.1]; exact ⟨f, rfl⟩, hjP f, rfl⟩))
  have hAlgebraicNumbersComplex : ∀ f, IsAlgebraic M (evQ f) := by
    intro f
    have h1 := PadicSections.G.FiniteOrbitAlgebraic.isAlgebraic_value_of_finite_orbit hp hU C C' hMd hMd' P Q O hO (j' f)
      (by rw [hL'.2.2.1]; exact ⟨f, rfl⟩) (hjQ f)
    have hle : (C.ptF (k0 K k Ω) P).toSubfield ≤ (algebraicClosure M Ω).toSubfield :=
      fun c hc => (mem_algebraicClosure_iff).2 (hpt c hc)
    have h2 : IsAlgebraic (algebraicClosure M Ω) (evQ f) := PadicSections.G.SubfieldIsFunctionField.alg_mono hle h1
    exact h2.restrictScalars M
  have le_preimage_slice_box : E ≤ (algebraicClosure M Ω).restrictScalars k := by
    refine adjoin_le_iff.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact (mem_restrictScalars k).2 ((mem_algebraicClosure_iff).2 (hPalg f))
    · rintro _ ⟨f, rfl⟩
      exact (mem_restrictScalars k).2 ((mem_algebraicClosure_iff).2 (hAlgebraicNumbersComplex f))
  have halgE : ∀ c ∈ E, IsAlgebraic M c := fun c hc =>
    (mem_algebraicClosure_iff).1 ((mem_restrictScalars k).1 (le_preimage_slice_box hc))
  have hfg : E.FG := by
    rw [hE, adjoin_union]
    exact fg_sup (PadicSections.G.FiniteOrbitAlgebraic.fg_range evP hFk.1) (PadicSections.G.FiniteOrbitAlgebraic.fg_range evQ hFk'.1)
  have hclE : ∀ c ∈ E, IsAlgebraic k c → c ∈ Set.range (algebraMap k Ω) := by
    intro c _ hc
    obtain ⟨c', hc'⟩ := PadicSections.G.SubfieldIsFunctionField.mem_of_alg (k0 K k Ω) hcl.1 (PadicSections.G.GenericPointNonconstant.alg_k0 hc)
    exact ⟨c', hc'⟩
  have hFE : IsFunField k E := PadicSections.G.SubfieldIsFunctionField.isFunField_sub E hfg x (hPE t') htk halgE hclE
  have hAT := PadicSections.G.SubfieldIsFunctionField.alg_top_of E x (hPE t') htk halgE
  have hab : ∀ W : HPlace k E, ∃ V : HPlace k Fk, W.1.comap a.toRingHom = V.1 := by
    intro W
    let R : IntermediateField k E := a.fieldRange
    have hMR : (adjoin k ({(⟨x, hPE t'⟩ : E)} : Set E)).toSubfield ≤ R.toSubfield :=
      adjoin_le_iff.2 (Set.singleton_subset_iff.2 ⟨t', rfl⟩)
    have hRalg : Algebra.IsAlgebraic R E :=
      ⟨fun y => PadicSections.G.SubfieldIsFunctionField.alg_mono hMR (hAT.isAlgebraic y)⟩
    have hne := PadicSections.G.MarkedCurveModel.PlacesAlgebraicExtension.comap_ne_top hRalg W.1 W.2.2
    refine ⟨⟨W.1.comap a.toRingHom, fun c => ?_, fun htop => hne ?_⟩, rfl⟩
    · rw [ValuationSubring.mem_comap]
      change a (algebraMap k Fk c) ∈ W.1
      rw [a.commutes]; exact W.2.1 c
    · rw [eq_top_iff]
      intro y _
      obtain ⟨f, hf⟩ := y.2
      have : f ∈ W.1.comap a.toRingHom := by rw [htop]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this ⊢
      change (y : E) ∈ W.1
      rw [← hf]; exact this
  refine ⟨E, inferInstance, inferInstance, a, b, E.val, hFE, hab, fun f => ⟨hjP f, rfl⟩,
    fun f => ⟨hjQ f, rfl⟩, ?_⟩
  rw [fieldRange_val]
  rfl

end PadicSections.G.PointPairFieldExistence
