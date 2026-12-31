import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicSubfield

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem trdeg_pointField_lt_aleph0 (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (hL : Algebra.trdeg K L < Cardinal.aleph0) (V : C.CurvePlace₂) :
    Algebra.trdeg K (C.ptF L V) < Cardinal.aleph0 := by
  obtain ⟨t, ht0, htV, htn⟩ := exists_regular_nonconstant_mem_baseFunctionField hGn hp hU C hC V
  have htL : t ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl ht0)
  have halg := (((hGv p K k Ω hp hU C hC L).2 V).2.2.2 t htL htV htn).2
  let E₂ : IntermediateField K Ω := L ⊔ IntermediateField.adjoin K {C.vl V t}
  have hle : C.ptF L V ≤ (algebraicClosure E₂ Ω).restrictScalars K := by
    intro b hb
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine isAlgebraic_of_forall_mem_intermediateField (IntermediateField.adjoin L {C.vl V t}) E₂ (fun x hx => ?_) (halg b hb)
    have e := IntermediateField.restrictScalars_adjoin_eq_sup K L {C.vl V t}
    change x ∈ L ⊔ IntermediateField.adjoin K {C.vl V t}
    rw [← e]
    exact (IntermediateField.mem_restrictScalars K).2 hx
  have h1 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono hle
  rw [PadicSections.G.TranscendenceDegreeSupBound.trdeg_cl_eq] at h1
  have h2 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le L (IntermediateField.adjoin K {C.vl V t})
  have h3 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le (K := K) ({C.vl V t} : Set Ω)
  rw [Cardinal.mk_singleton] at h3
  exact h1.trans_lt (h2.trans_lt (Cardinal.add_lt_aleph0 hL (h3.trans_lt Cardinal.one_lt_aleph0)))

theorem iSup_fin {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ι : Type}
    (s : Finset ι) (E : ι → IntermediateField K Ω)
    (h : ∀ i ∈ s, Algebra.trdeg K (E i) < Cardinal.aleph0) :
    Algebra.trdeg K ↥(⨆ i ∈ s, E i) < Cardinal.aleph0 := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le (K := K) (∅ : Set Ω)
    rw [IntermediateField.adjoin_empty] at h0
    have e : (⨆ i ∈ (∅ : Finset ι), E i) = ⊥ := by simp
    rw [e]
    exact h0.trans_lt (by simp [Cardinal.aleph0_pos])
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    exact (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _).trans_lt (Cardinal.add_lt_aleph0
      (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end PadicSections.G.ThetaVarieties
