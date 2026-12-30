import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.ValuesOfFunctions
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicSubfield
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.CommonClosedField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem trdeg_sup_iSup_pointField_family_lt_aleph0 (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (hL : Algebra.trdeg K L < Cardinal.aleph0) (P : Fin C.g → C.CurvePlace₂) (s : Finset (Fin C.g)) :
    Algebra.trdeg K ↥(L ⊔ ⨆ i' ∈ s, C.ptF L (P i')) < Cardinal.aleph0 := by
  induction s using Finset.induction_on with
  | empty =>
    have e : L ⊔ (⨆ i' ∈ (∅ : Finset (Fin C.g)), C.ptF L (P i')) = L := by simp
    rw [e]; exact hL
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    have e : L ⊔ (C.ptF L (P a) ⊔ ⨆ i' ∈ s, C.ptF L (P i')) =
        (L ⊔ ⨆ i' ∈ s, C.ptF L (P i')) ⊔ C.ptF L (P a) := by
      rw [sup_comm (C.ptF L (P a)), sup_assoc]
    rw [e]
    exact (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _).trans_lt
      (Cardinal.add_lt_aleph0 ih (trdeg_pointField_lt_aleph0 hGn hGv hp hU C hC L hL (P a)))

theorem exists_closed_field_generic_of_other_points_rational (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints L P) (j : Fin C.g) :
    ∃ E : IntermediateField K Ω, IsAlgClosedFiniteTrdeg E ∧ (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) ≤ E ∧
      C.IsGenericPointOver E (P j) ∧ ∀ i', i' ≠ j → C.IsRationalPointOver E (P i') := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set Lj := L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i') with hLj
  have hLj' : Lj = L ⊔ ⨆ i' ∈ Finset.univ.erase j, C.ptF L (P i') := by
    rw [hLj]; congr 1; refine iSup_congr fun i' => ?_; simp [Finset.mem_erase]
  have htr : Algebra.trdeg K Lj < Cardinal.aleph0 := by
    rw [hLj']; exact trdeg_sup_iSup_pointField_family_lt_aleph0 hGn hGv hp hU C hC L hL.2 P _
  let S := algebraicClosure ↥Lj Ω
  let E : IntermediateField K Ω := S.restrictScalars K
  have h1 : Lj ≤ E := fun x hx => by
    show x ∈ algebraicClosure ↥Lj Ω
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : ↥Lj)
  have hE : IsAlgClosedFiniteTrdeg E := by
    refine ⟨?_, ?_⟩
    · show IsAlgClosed (algebraicClosure ↥Lj Ω)
      exact (IsAlgClosed.algebraicClosure_eq_bot_iff (F := ↥(algebraicClosure ↥Lj Ω)) (E := Ω)).mp
        (algebraicClosure.algebraicClosure_eq_bot (F := ↥Lj) (E := Ω))
    · exact (PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq Lj).trans_lt htr
  refine ⟨E, hE, h1, ?_, ?_⟩
  · by_contra hn
    obtain ⟨t, ht0, htV, htn⟩ := exists_regular_nonconstant_mem_baseFunctionField hGn hp hU C hC (P j)
    have htE : t ∈ C.FunctionSubfieldOver E := Subfield.subset_closure (Or.inl ht0)
    have htLj : t ∈ C.FunctionSubfieldOver Lj := Subfield.subset_closure (Or.inl ht0)
    have halg : IsAlgebraic ↥E (C.vl (P j) t) :=
      ((hGv p K k Ω hp hU C hC E).2 (P j)).2.2.1 hn _ (placeValue_mem_ptF C E (P j) t htE htV)
    have htr2 : Transcendental ↥Lj (C.vl (P j) t) :=
      ((((hGv p K k Ω hp hU C hC Lj).2 (P j)).2.2.2 t htLj htV htn).1).1 (hP j)
    have : FaithfulSMul ↥Lj ↥S := (faithfulSMul_iff_algebraMap_injective ↥Lj ↥S).2 (algebraMap ↥Lj ↥S).injective
    have htr3 : Transcendental ↥S (C.vl (P j) t) := (Algebra.IsAlgebraic.transcendental_iff ↥Lj ↥S).1 htr2
    let f : ↥E →+* ↥S :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine htr3 (halg.ringHom_of_comp_eq f (RingHom.id Ω) ?_ ?_)
    · intro x y hxy; exact Subtype.ext (congrArg Subtype.val hxy)
    · exact RingHom.ext fun x => rfl
  · intro i' hi'
    refine (hPv p K k Ω hp hU C hC E (P i')).2 fun f hf hfV => h1 ?_
    have h2 : C.ptF L (P i') ≤ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i') :=
      le_iSup₂_of_le (f := fun i' (_ : i' ≠ j) => C.ptF L (P i')) i' hi' le_rfl
    exact le_sup_right (a := L) (h2 (placeValue_mem_ptF C L (P i') f (Subfield.subset_closure (Or.inl hf)) hfV))

end PadicSections.G.Mv
