import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem algebraicIndependent_algebraicClosure_adjoin {T T' : Set Ω} (d : Disjoint T T') (h : AlgebraicIndependent k ((↑) : ↥(T ∪ T') → Ω)) :
    AlgebraicIndependent (algebraicClosure (adjoin k T') Ω) ((↑) : T → Ω) := by
  refine .algebraicClosure (algebraicIndependent_adjoin_iff.2 ?_)
  have := h.adjoin_of_disjoint (s := (↑) ⁻¹' T') (t := (↑) ⁻¹' T) (d.symm.preimage _)
  rw [Set.image_preimage_eq_of_subset (fun y o => ⟨⟨y, .inr o⟩, rfl⟩)] at this
  exact this.comp (fun x : T => ⟨⟨x.1, .inl x.2⟩, x.2⟩) fun a b e => Subtype.ext (congrArg (·.1.1) e)
theorem mem_adjoin_of_isAlgebraic_of_mem_adjoin [IsAlgClosed k] {M ι : Type} [Field M] [Algebra k M] [Algebra M Ω] [IsScalarTower k M Ω] {x : ι → Ω} (h : AlgebraicIndependent M x) {z : Ω}
    (a : IsAlgebraic (adjoin k (Set.range x)) z) (m : z ∈ adjoin M (Set.range x)) : z ∈ adjoin k (Set.range x) := by
  have hk : AlgebraicIndependent k x := h.restrictScalars (algebraMap k M).injective
  obtain ⟨y, y0, i⟩ := (isAlgebraic_adjoin_iff.1 a).exists_integral_multiple
  have ym : y.1 ∈ adjoin k (Set.range x) := algebra_adjoin_le_adjoin k _ y.2
  have wm : y.1 * z ∈ adjoin M (Set.range x) := mul_mem ((adjoin_le_iff (T := (adjoin M (Set.range x)).restrictScalars k)).2 (subset_adjoin M _) ym) m
  suffices y.1 * z ∈ adjoin k (Set.range x) by
    have := mul_mem (inv_mem ym) this
    rwa [inv_mul_cancel_left₀ (fun e => y0 (Subtype.ext e))] at this
  let _ : Algebra (MvPolynomial ι k) (MvPolynomial ι M) := MvPolynomial.algebraMvPolynomial
  let _ : Algebra (MvPolynomial ι M) Ω := (MvPolynomial.aeval (R := M) x).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι k) Ω := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι k) (MvPolynomial ι M) Ω := .of_algebraMap_eq fun q => (MvPolynomial.aeval_map_algebraMap M x q).symm
  have i1 : IsIntegral (MvPolynomial ι k) (y.1 * z) := i.map_of_comp_eq hk.repr.toRingHom (RingHom.id Ω) (RingHom.ext hk.aeval_repr)
  have j : Function.Injective (Algebra.ofId (MvPolynomial ι M) Ω) := h
  let f := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial ι M)) j
  have e : f (h.reprField ⟨_, wm⟩) = y.1 * z := h.lift_reprField _
  obtain ⟨q, u⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff f f.toRingHom.injective).1 (e ▸ i1.tower_top))
  rw [← u, f.commutes] at e
  rw [← e] at i1 ⊢
  have c := CompatibilityTheory.MvPolynomial.isIntegral_iff_isIntegral_coeff.1 ((CompatibilityTheory.isIntegral_algebraMap_iff j).1 i1)
  change MvPolynomial.aeval x q ∈ _
  rw [MvPolynomial.aeval_def, CompatibilityTheory.MvPolynomial.eval₂_eq]
  refine sum_mem fun n _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (subset_adjoin k _ (Set.mem_range_self i)) _)
  obtain ⟨b, v⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (c n)))
  rw [← v, ← IsScalarTower.algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ b
theorem exists_algebraicClosure_algebraicIndependent {T T' : Set Ω} (d : Disjoint T T') (h : AlgebraicIndependent k ((↑) : ↥(T ∪ T') → Ω)) : ∃ M : IntermediateField k Ω,
    (∀ y, y ∈ M ↔ IsAlgebraic (adjoin k T') y) ∧ AlgebraicIndependent M ((↑) : T → Ω) ∧ (IsAlgClosed Ω → IsAlgClosed M) :=
  ⟨(algebraicClosure (adjoin k T') Ω).restrictScalars k, fun _ => mem_algebraicClosure_iff, algebraicIndependent_algebraicClosure_adjoin d h, fun _ => (algebraicClosure.isAlgClosure (adjoin k T') Ω).isAlgClosed⟩
theorem freeFieldsLinearlyDisjoint_holds : FreeFieldsLinearlyDisjoint := fun k Ω _ _ _ _ _ T T' z d h a m => by
  obtain ⟨M, e, i, -⟩ := exists_algebraicClosure_algebraicIndependent d h
  have := mem_adjoin_of_isAlgebraic_of_mem_adjoin (k := k) i (z := z)
  rw [Subtype.range_coe] at this
  refine this a ((adjoin_le_iff (T := (adjoin M T).restrictScalars k)).2 ?_ m)
  rintro y (o | o)
  · exact subset_adjoin M T o
  · exact IntermediateField.algebraMap_mem (adjoin M T) ⟨y, (e y).2 o⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
