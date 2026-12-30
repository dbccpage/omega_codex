import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.RingTheory.Algebraic.Integral

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

section Fld
variable {k k' : Type} [Field k] [Field k'] [Algebra k k']

theorem isAlgebraic_adjoin_mono {T T' : Set k'} (hT : T ⊆ T') {x : k'}
    (hx : IsAlgebraic (IntermediateField.adjoin k T) x) : IsAlgebraic (IntermediateField.adjoin k T') x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at hx ⊢
  exact hx.tower_top_of_subalgebra_le (Algebra.adjoin_mono hT)

theorem isAlgebraic_adjoin_of_mem₂ {T : Set k'} {x : k'} (hx : x ∈ T) : IsAlgebraic (IntermediateField.adjoin k T) x :=
  isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin k T hx⟩ : IntermediateField.adjoin k T)

theorem le_card_of_algebraicIndependent_of_isAlgebraic {n : ℕ} (s : Fin n → k') (hs : AlgebraicIndependent k s) (T : Finset k')
    (hT : ∀ i, IsAlgebraic (IntermediateField.adjoin k (T : Set k')) (s i)) : n ≤ T.card := by
  classical
  have hI : (AlgebraicIndependent.matroid k k').Indep (Set.range s) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hs.to_subtype_range
  have hsub : Set.range s ⊆ (AlgebraicIndependent.matroid k k').closure (T : Set k') := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hT i)
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := (hs.injective.encard_range.ge.trans h1).trans (Matroid.eRk_le_encard _ _)
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  simpa using h2

end Fld

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] {k' : Type} [Field k']
  [Algebra k k']

theorem algHom_ratFunc_mem_adjoin_X (φ : M →ₐ[k] k') (g : RatFunc k) : φ (algebraMap (RatFunc k) M g) ∈
    IntermediateField.adjoin k {φ (algebraMap (RatFunc k) M RatFunc.X)} := by
  set L := IntermediateField.adjoin k {φ (algebraMap (RatFunc k) M RatFunc.X)}
  have polarization_condition : ∀ q : Polynomial k,
      φ (algebraMap (RatFunc k) M (algebraMap (Polynomial k) (RatFunc k) q)) ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, map_add]
      exact add_mem ha hb
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        map_mul, map_pow, map_mul, map_pow]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self k _) n)
      have h1 : algebraMap (RatFunc k) M (RatFunc.C c) = algebraMap k M c := by
        rw [IsScalarTower.algebraMap_apply k (RatFunc k) M]
        rfl
      rw [h1, φ.commutes]
      exact L.algebraMap_mem c
  rw [← RatFunc.num_div_denom g, map_div₀, map_div₀]
  exact div_mem (polarization_condition _) (polarization_condition _)

theorem isAlgebraic_adjoin_X_algHom_apply (φ : M →ₐ[k] k') (a : M) :
    IsAlgebraic (IntermediateField.adjoin k {φ (algebraMap (RatFunc k) M RatFunc.X)}) (φ a) := by
  set L := IntermediateField.adjoin k {φ (algebraMap (RatFunc k) M RatFunc.X)}
  obtain ⟨P, hP0, hPa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) a
  let ψ : RatFunc k →+* L :=
    ((φ : M →+* k').comp (algebraMap (RatFunc k) M)).codRestrict L (fun g => algHom_ratFunc_mem_adjoin_X φ g)
  refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hP0, ?_⟩
  have h1 : (algebraMap L k').comp ψ = (φ : M →+* k').comp (algebraMap (RatFunc k) M) := by
    ext g; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, h1]
  refine (Polynomial.hom_eval₂ P _ (φ : M →+* k') a).symm.trans ?_
  rw [← Polynomial.aeval_def, hPa, map_zero]

theorem apply_algHom_eq_of_fixes_algebraic (φ : M →ₐ[k] k') (T : Set k') (hT : φ (algebraMap (RatFunc k) M RatFunc.X) ∈ T)
    (τ : k' ≃ₐ[k] k') (hτ : ∀ c : k', IsAlgebraic (IntermediateField.adjoin k T) c → τ c = c) (a : M) :
    τ (φ a) = φ a :=
  hτ _ (isAlgebraic_adjoin_mono (Set.singleton_subset_iff.mpr hT) (isAlgebraic_adjoin_X_algHom_apply φ a))

end
end AbsoluteGrothendieck.CurveSurfaceGroup
