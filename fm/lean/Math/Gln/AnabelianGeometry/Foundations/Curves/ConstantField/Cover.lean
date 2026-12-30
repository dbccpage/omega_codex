import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.FrobeniusStatements

namespace PadicSections
namespace G

section
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

private theorem tCover_int (x : M ka K l) : IsIntegral K x :=
  (IntermediateField.coe_isIntegral_iff).1
    (Algebra.IsIntegral.isIntegral (R := K) (x : AlgebraicClosure K))

private theorem tCover_fg (E : IntermediateField K (M ka K l)) [FiniteDimensional K E] : E.FG := by
  apply IntermediateField.fg_of_fg_toSubalgebra
  apply Subalgebra.fg_of_fg_toSubmodule
  have : Module.Finite K E.toSubalgebra.toSubmodule := inferInstanceAs (Module.Finite K E)
  exact Module.Finite.iff_fg.1 this

private noncomputable def tCover_S (T : Set (M ka K l)) : Set (M ka K l) :=
  ⋃ z ∈ T, ((minpoly K z).rootSet (M ka K l) : Set (M ka K l))

private theorem mem_rootSet_minpoly_iff_aeval_eq_zero {z y : M ka K l} :
    y ∈ ((minpoly K z).rootSet (M ka K l) : Set (M ka K l)) ↔ Polynomial.aeval y (minpoly K z) = 0 :=
  Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (tCover_int z))

private theorem tCover_self {T : Set (M ka K l)} {z : M ka K l} (hz : z ∈ T) : z ∈ tCover_S T :=
  Set.mem_biUnion hz (mem_rootSet_minpoly_iff_aeval_eq_zero.2 (minpoly.aeval K z))

private noncomputable def tCover_N (T : Set (M ka K l)) : Subgroup (Gal ka K l) where
  carrier := {g | ∀ y ∈ tCover_S T, g y = y}
  mul_mem' := by
    intro g h hg hh y hy
    show g (h y) = y
    rw [hh y hy, hg y hy]
  one_mem' := by
    intro y _
    rfl
  inv_mem' := by
    intro g hg y hy
    show g.symm y = y
    rw [AlgEquiv.symm_apply_eq]
    exact (hg y hy).symm

private theorem tCover_normal (T : Set (M ka K l)) : (tCover_N T).Normal := by
  constructor
  intro h hh g y hy
  have hy' : g.symm y ∈ tCover_S T := by
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 hy
    refine Set.mem_biUnion hz ?_
    rw [mem_rootSet_minpoly_iff_aeval_eq_zero] at hyz ⊢
    have e : Polynomial.aeval (g.symm y) (minpoly K z) = g.symm (Polynomial.aeval y (minpoly K z)) :=
      Polynomial.aeval_algHom_apply (g.symm : Gal ka K l).toAlgHom y (minpoly K z)
    rw [e, hyz, map_zero]
  show g (h (g.symm y)) = y
  rw [hh (g.symm y) hy']
  exact g.apply_symm_apply y

private theorem tCover_open {T : Set (M ka K l)} (hT : T.Finite) : IsOpenSub (tCover_N T) := by
  have hfin : (tCover_S T).Finite :=
    hT.biUnion (fun z _ => (minpoly K z).rootSet_finite (M ka K l))
  have : Finite (tCover_S T) := hfin.to_subtype
  have : FiniteDimensional K (IntermediateField.adjoin K (tCover_S T)) :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => tCover_int y)
  unfold IsOpenSub
  refine Subgroup.isOpen_mono ?_
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K (tCover_S T)))
  intro g hg y hy
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg
  exact hg y (IntermediateField.subset_adjoin K _ hy)

end

theorem tCoverLeaf : TCoverLeaf := by
  intro ka K _ _ l H hH xs
  have h1 : (H : Set (Gal ka K l)) ∈ nhds (1 : Gal ka K l) := hH.mem_nhds H.one_mem
  obtain ⟨E, hE, hEH⟩ := (krullTopology_mem_nhds_one_iff K (M ka K l) _).1 h1
  obtain ⟨t, ht, rfl⟩ := IntermediateField.fg_def.1 (tCover_fg E)
  let T : Set (M ka K l) := (xs : Set (M ka K l)) ∪ t
  have hT : T.Finite := (Finset.finite_toSet xs).union ht
  refine ⟨tCover_N T, tCover_open hT, tCover_normal T, ?_, ?_⟩
  · have hle : IntermediateField.adjoin K t ≤ IntermediateField.fixedField (tCover_N T) := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rintro ⟨g, hg⟩
      exact hg y (tCover_self (Or.inr hy))
    intro g hg
    exact hEH ((IntermediateField.le_iff_le _ _).1 hle hg)
  · intro x hx g hg
    exact hg x (tCover_self (Or.inl hx))

end G
end PadicSections
