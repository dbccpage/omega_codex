import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem linearIndependent_algebraMap_swap {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (ι : Type) (b : ι → Om) (hb : LinearIndependent k b) :
    LinearIndependent L (fun i => algebraMap Om F (b i)) := by
  letI : Algebra k F := ((algebraMap L F).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k Om F := IsScalarTower.of_algebraMap_eq (fun c => (hc c).symm)
  let f := IsScalarTower.toAlgHom k Om F
  let A := f.fieldRange
  let i := AlgEquiv.ofInjectiveField f
  have H : A.LinearDisjoint L := by
    refine IntermediateField.LinearDisjoint.of_basis_right' (Module.Basis.ofVectorSpace k L) ?_
    have h0 := hli _ _ (Module.Basis.ofVectorSpace k L).linearIndependent
    exact h0.map_of_surjective_injective i (AddMonoidHom.id F) i.surjective (fun _ h => h)
      (fun _ _ => by simp_rw [Algebra.smul_def]; rfl)
  have ha : LinearIndependent k (fun j => i (b j)) := hb.map' i.toLinearEquiv.toLinearMap
    i.toLinearEquiv.ker
  exact H.linearIndependent_left ha

theorem adjoin_range_eq_top_symm {Om L F : Type} [Field Om] [Field L] [Field F] [Algebra Om F] [Algebra L F]
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤) :
    IntermediateField.adjoin L (Set.range (algebraMap Om F)) = ⊤ := by
  apply eq_top_iff.2
  intro f _
  have hf : f ∈ (IntermediateField.adjoin Om (Set.range (algebraMap L F))).toSubfield := by
    rw [htop]; trivial
  rw [IntermediateField.adjoin_toSubfield] at hf
  refine (Subfield.closure_le.2 ?_) hf
  rintro y (⟨c, rfl⟩ | ⟨a, rfl⟩)
  · exact IntermediateField.subset_adjoin L _ ⟨c, rfl⟩
  · exact (IntermediateField.adjoin L (Set.range (algebraMap Om F))).algebraMap_mem a

theorem exists_valuation_sub_lt_one_of_deg_eq_one {k L : Type} [Field k] [Field L] [Algebra k L] (Q : HPlace k L)
    (hQ : Q.deg = 1) (q : L) (hq : q ∈ Q.1) :
    ∃ c : k, Q.1.valuation (q - algebraMap k L c) < 1 := by
  set v : Q.ring ⧸ (Q.max).comap Q.ring.subtype := Submodule.Quotient.mk ⟨1, Q.1.one_mem⟩
  have hv : v ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have : Q.1.valuation 1 < 1 := h
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 hQ
    (Submodule.Quotient.mk ⟨q, hq⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h1 : Q.1.valuation ((c • (1 : L)) - q) < 1 := hc
  rw [Algebra.smul_def, mul_one] at h1
  rw [← Valuation.map_neg, neg_sub]; exact h1

end G
end PadicSections
