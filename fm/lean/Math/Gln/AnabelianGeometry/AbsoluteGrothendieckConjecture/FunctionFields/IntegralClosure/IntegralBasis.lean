import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField nonZeroDivisors
open Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

attribute [local instance 10] places_alg
attribute [local instance] places_tower

theorem isIntegral_of_mem_regularOffInfinity {y : F} (hy : y ∈ RegularOffInfinity k F) : IsIntegral k[X] y := by
  by_contra hni
  have hnot : y ∉ (integralClosure k[X] F).toSubring := hni
  obtain ⟨W, hRW, hW⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  have polarization_condition : ∀ f : k[X], algebraMap k[X] F f ∈ W :=
    fun f => hRW (isIntegral_algebraMap (R := k[X]) (x := f))
  have hk : ∀ c : k, algebraMap k F c ∈ W := by
    intro c
    have h1 : algebraMap k F c = algebraMap k[X] F (Polynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply k (RatFunc k) F]
      show _ = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (Polynomial.C c))
      rw [RatFunc.algebraMap_C]
      rfl
    rw [h1]; exact polarization_condition _
  have htop : W ≠ ⊤ := fun h => hW (h ▸ trivial)
  let W' : Place k F := ⟨W, hk, htop⟩
  have hinf : ¬ LiesOverInfty W' := by
    unfold LiesOverInfty
    rw [not_lt, W.valuation_le_one_iff]
    have : algebraMap (RatFunc k) F RatFunc.X = algebraMap k[X] F Polynomial.X := by
      show _ = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) Polynomial.X)
      rw [RatFunc.algebraMap_X]
    rw [this]; exact polarization_condition _
  exact hW (hy W' hinf)

theorem mem_regularOffInfinity_iff_isIntegralElem (e : F) : e ∈ RegularOffInfinity k F ↔
    ((algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))).IsIntegralElem e := by
  constructor
  · intro h; exact isIntegral_of_mem_regularOffInfinity h
  · intro h V hV
    exact places_mem_of_isIntegral V.1 _ (mem_of_not_liesOverInfty V hV) h

theorem exists_integral_basis_regularOffInfinity : ∃ b : Module.Basis (Fin (Module.finrank (RatFunc k) F)) (RatFunc k) F, ∀ e : F,
    e ∈ RegularOffInfinity k F ↔ ∀ i : Fin (Module.finrank (RatFunc k) F), ∃ q : k[X],
      b.repr e i = algebraMap k[X] (RatFunc k) q := by
  classical
  haveI : Module.Finite k[X] (integralClosure k[X] F) :=
    IsIntegralClosure.finite k[X] (RatFunc k) F (integralClosure k[X] F)
  haveI : Module.IsTorsionFree k[X] F := .trans_faithfulSMul k[X] (RatFunc k) F
  haveI : Module.IsTorsionFree k[X] (integralClosure k[X] F) := IsIntegralClosure.isTorsionFree k[X] F
  haveI : Module.Free k[X] (integralClosure k[X] F) := Module.free_of_finite_type_torsion_free'
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure k[X] F) k[X]⁰) F :=
    IsIntegralClosure.isLocalization k[X] (RatFunc k) F (integralClosure k[X] F)
  let b0 := Module.Free.chooseBasis k[X] (integralClosure k[X] F)
  let b1 := b0.localizationLocalization (RatFunc k) k[X]⁰ F
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex k[X] (integralClosure k[X] F)) =
      Module.finrank (RatFunc k) F := (Module.finrank_eq_card_basis b1).symm
  let σ := Fintype.equivFinOfCardEq hcard
  refine ⟨b1.reindex σ, fun e => ⟨fun he i => ?_, fun he => ?_⟩⟩
  · have hint : IsIntegral k[X] e := isIntegral_of_mem_regularOffInfinity he
    have h1 : e = algebraMap (integralClosure k[X] F) F ⟨e, hint⟩ := rfl
    rw [Module.Basis.repr_reindex_apply, h1, Module.Basis.localizationLocalization_repr_algebraMap]
    exact ⟨_, rfl⟩
  · have hmem : e ∈ integralClosure k[X] F := by
      rw [← (b1.reindex σ).sum_repr e]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨q, hq⟩ := he i
      rw [hq, Algebra.smul_def]
      refine Subalgebra.mul_mem _ ?_ ?_
      · exact Subalgebra.algebraMap_mem (integralClosure k[X] F) q
      · rw [Module.Basis.reindex_apply, Module.Basis.localizationLocalization_apply]
        exact (b0 _).2
    exact (mem_regularOffInfinity_iff_isIntegralElem e).mpr hmem

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
