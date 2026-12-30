import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Composita

noncomputable section

open Classical

namespace PadicSections.G.BaseChangeTranscendenceDegree

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂ PadicSections.G.BaseChangeAdjoin

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem adj_eq (S : IntermediateField K Ω) :
    (IntermediateField.adjoin k (S : Set Ω)).restrictScalars K =
      (IntermediateField.adjoin S (k0 K k Ω : Set Ω)).restrictScalars K := by
  apply le_antisymm
  · have hk : k0 K k Ω ≤ (IntermediateField.adjoin S (k0 K k Ω : Set Ω)).restrictScalars K :=
      fun x hx => IntermediateField.subset_adjoin S _ hx
    have : IntermediateField.adjoin k (S : Set Ω) ≤ ofK _ hk := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact (IntermediateField.adjoin S (k0 K k Ω : Set Ω)).algebraMap_mem ⟨x, hx⟩
    exact fun x hx => this hx
  · intro x hx
    let E : IntermediateField S Ω :=
      { (IntermediateField.adjoin k (S : Set Ω)).toSubfield with
        algebraMap_mem' := fun c => le_up (k := k) S c.2 }
    have : IntermediateField.adjoin S (k0 K k Ω : Set Ω) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      obtain ⟨c, rfl⟩ := (mem_k0 y).1 hy
      exact (IntermediateField.adjoin k (S : Set Ω)).algebraMap_mem c
    exact this hx

theorem trdeg_up (hA : Algebra.IsAlgebraic K k) (S : IntermediateField K Ω) :
    Algebra.trdeg k (IntermediateField.adjoin k (S : Set Ω)) = Algebra.trdeg K S := by
  rw [← trdeg_restrictScalars_of_isAlgebraic hA, adj_eq]
  have hI : Algebra.IsAlgebraic S (IntermediateField.adjoin S (k0 K k Ω : Set Ω)) := by
    apply IntermediateField.isAlgebraic_adjoin
    intro x hx
    obtain ⟨c, rfl⟩ := (mem_k0 x).1 hx
    have hc : IsIntegral K c := (hA.isAlgebraic c).isIntegral
    have h1 : IsIntegral K (algebraMap k Ω c) := hc.map (IsScalarTower.toAlgHom K k Ω)
    exact h1.tower_top
  have h0 : Algebra.trdeg S (IntermediateField.adjoin S (k0 K k Ω : Set Ω)) = 0 := by
    haveI := hI; exact trdeg_eq_zero
  haveI : FaithfulSMul S (IntermediateField.adjoin S (k0 K k Ω : Set Ω)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap S _).injective
  haveI : FaithfulSMul K S := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap K S).injective
  have e := trdeg_add_eq K S (A := IntermediateField.adjoin S (k0 K k Ω : Set Ω))
  rw [h0, add_zero] at e
  exact e.symm

end PadicSections.G.BaseChangeTranscendenceDegree
