import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.NonConstantTranscendental
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.AlgebraicityExchange

noncomputable section

namespace PadicSections
namespace G

open HE

section

variable (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
  [Algebra ka K] [CharP (Cl K) p]

omit [Fact p.Prime] [CharP (Cl K) p] in
theorem algebraMap_mem_kSet (c : ka) : algebraMap ka (Cl K) c ∈ kSet (K := K) p := by
  have := Fintype.ofFinite ka
  obtain ⟨n, hp', hcard⟩ := FiniteField.card ka p
  refine ⟨n, n.2, ?_⟩
  rw [← map_pow, ← hcard, FiniteField.pow_card]

theorem algebraMap_mem_adjoin_closureConstants (x : K) :
    ∀ r ∈ IntermediateField.adjoin ka {x}, algebraMap K (Cl K) r ∈
      (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {algebraMap K (Cl K) x}).toSubfield := by
  intro r hr
  induction hr using IntermediateField.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.1 hy]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ (⟨_, algebraMap_mem_kSet p ka K c⟩ : ClosureConstantsSubfield (K := K) p)
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact inv_mem ha
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

theorem isAlgebraic_adjoin_closureConstants (x : K) (hx : Algebra.IsAlgebraic (IntermediateField.adjoin ka {x}) K)
    (z : Cl K) : IsAlgebraic
      (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {algebraMap K (Cl K) x}).toSubfield z := by
  set M0 := (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {algebraMap K (Cl K) x}).toSubfield
  set Kim := (algebraMap K (Cl K)).fieldRange
  have hK : ∀ k : K, IsAlgebraic M0 (algebraMap K (Cl K) k) := by
    intro k
    have h1 : IsAlgebraic (IntermediateField.adjoin ka {x}) (algebraMap K (Cl K) k) :=
      (Algebra.IsAlgebraic.isAlgebraic k).algebraMap
    refine isAlgebraic_subfield_of_algebraMap_mem M0 (fun r => ?_) h1
    rw [IsScalarTower.algebraMap_apply (IntermediateField.adjoin ka {x}) K (Cl K)]
    exact algebraMap_mem_adjoin_closureConstants p ka K x r r.2
  have hz : IsAlgebraic Kim z :=
    isAlgebraic_subfield_of_algebraMap_mem Kim (fun k => ⟨k, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic z)
  set A := Subfield.closure ((M0 : Set (Cl K)) ∪ Kim)
  have hA := isAlgebraic_of_mem_subfield_closure M0 Kim (by rintro _ ⟨k, rfl⟩; exact hK k)
  have h1 : Kim ≤ A := fun y hy => Subfield.subset_closure (Or.inr hy)
  have h2 : M0 ≤ A := fun y hy => Subfield.subset_closure (Or.inl hy)
  exact subfield_isAlgebraic_trans₂ h2 hA (subfield_isAlgebraic_mono₂ h1 hz)

end

theorem isAlgebraic_closure_over_adjoin_nonConstant (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] [CharP (Cl K) p] (hF : B.IsFunField ka K) (s0 : Cl K)
    (hk : s0 ∉ kSet (K := K) p) (z : Cl K) :
    IsAlgebraic (IntermediateField.adjoin (ClosureConstantsSubfield (K := K) p) {s0}) z := by
  obtain ⟨x, -, hx⟩ := hF.2.1
  set kb := ClosureConstantsSubfield (K := K) p
  set X := algebraMap K (Cl K) x
  set F := IntermediateField.adjoin kb {s0}
  have hX : IsAlgebraic F X :=
    isAlgebraic_adjoin_exchange (transcendental_of_not_mem_kSet p hk) (isAlgebraic_adjoin_closureConstants p ka K x hx s0)
  set M0 := (IntermediateField.adjoin kb {X}).toSubfield
  set A := Subfield.closure ((F.toSubfield : Set (Cl K)) ∪ {X})
  have hA := isAlgebraic_of_mem_subfield_closure F.toSubfield {X} (by rintro _ rfl; exact hX)
  have h1 : M0 ≤ A := by
    change (IntermediateField.adjoin kb {X}).toSubfield ≤ A
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 ?_
    rintro y (⟨c, rfl⟩ | hy)
    · exact Subfield.subset_closure (Or.inl (F.algebraMap_mem c))
    · exact Subfield.subset_closure (Or.inr hy)
  have h2 : F.toSubfield ≤ A := fun y hy => Subfield.subset_closure (Or.inl hy)
  exact subfield_isAlgebraic_trans₂ h2 hA (subfield_isAlgebraic_mono₂ h1 (isAlgebraic_adjoin_closureConstants p ka K x hx z))

end G
end PadicSections

end
