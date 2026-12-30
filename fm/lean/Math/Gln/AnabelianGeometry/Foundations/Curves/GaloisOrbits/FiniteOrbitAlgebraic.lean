import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.GenericPointInfiniteOrbit
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.FiniteOrbitAlgebraic

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence IntermediateField

theorem fg_range {k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
    (f : F →ₐ[k] Ω) (h : (⊤ : IntermediateField k F).FG) : (adjoin k (Set.range f)).FG := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.image f, ?_⟩
  rw [Finset.coe_image, ← adjoin_map, hs, ← AlgHom.fieldRange_eq_map,
    show Set.range f = (f.fieldRange : Set Ω) from (AlgHom.coe_fieldRange f).symm, adjoin_self]

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem mem_pointField_of_mem_adjoin {C : Cv K Ω} (P : C.CurvePlace₂) {c : Ω}
    (hc : c ∈ adjoin k (C.ptF (k0 K k Ω) P : Set Ω)) : c ∈ C.ptF (k0 K k Ω) P := by
  let Lk : IntermediateField k Ω := Subfield.toIntermediateField (C.ptF (k0 K k Ω) P).toSubfield
    (fun c => subset_adjoin K _ (Or.inl ⟨c, rfl⟩))
  exact ((adjoin_le_iff.2 (fun y hy => hy)) : adjoin k (C.ptF (k0 K k Ω) P : Set Ω) ≤ Lk) hc

theorem isAlgebraic_value_of_finite_orbit {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C C' : Cv K Ω) (hMd : C.IsCurveModelWithThetaCharacteristic) (hMd' : C'.IsCurveModelWithThetaCharacteristic)
    (P : C.CurvePlace₂) (Q : C'.CurvePlace₂) (O : C'.Dv)
    (hO : Orb C' (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω) Q O)
    (f' : C'.F) (hf' : f' ∈ C'.FunctionSubfieldOver (k0 K k Ω)) (hfQ : f' ∈ Q.1) :
    IsAlgebraic (C.ptF (k0 K k Ω) P) (C'.vl Q f') := by
  have hk0 : k0 K k Ω ≤ C.ptF (k0 K k Ω) P := PadicSections.G.GenericPointInfiniteOrbit.le_pointField₆ C _ P
  have hcl := (c0_of p K k Ω hp hU).1
  have htr : Algebra.trdeg K (C.ptF (k0 K k Ω) P) < Cardinal.aleph0 :=
    trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C hMd.1 (k0 K k Ω) hcl.2 P
  have hfin : {V : C'.CurvePlace₂ | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) ∧
      C'.gp σ Q = V}.Finite := by
    refine hO.1.subset fun V hV => ?_
    obtain ⟨σ, hσ, hσV⟩ := hV
    exact ⟨σ, fun c hc => hσ c (mem_pointField_of_mem_adjoin P hc), hσV⟩
  have hng := PadicSections.G.GenericPointInfiniteOrbit.not_isGenericPoint_of_finite_orbit hp hU C' hMd'.1 _ hk0 htr Q hfin
  exact ((genericValuesStatement_holds p K k Ω hp hU C' hMd'.1 (C.ptF (k0 K k Ω) P)).2 Q).2.2.1 hng _
    (subset_adjoin K _ (Or.inr ⟨f', PadicSections.G.GenericPointInfiniteOrbit.functionFieldOver_mono C' hk0 hf', hfQ, rfl⟩))

end PadicSections.G.FiniteOrbitAlgebraic
