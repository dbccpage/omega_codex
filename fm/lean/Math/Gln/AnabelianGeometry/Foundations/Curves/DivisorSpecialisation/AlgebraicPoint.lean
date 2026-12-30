import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.UnitAlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.ExtensionOfPlaces
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem residue_constant_unique {k M : Type} [Field k] [Field M] [Algebra k M] (W : ValuationSubring M)
    (hk : ∀ c : k, algebraMap k M c ∈ W) {a : M} {c c' : k} (h : W.valuation (a - algebraMap k M c) < 1)
    (h' : W.valuation (a - algebraMap k M c') < 1) : c = c' := by
  by_contra hne
  have hd : c - c' ≠ 0 := sub_ne_zero.2 hne
  have h1 : W.valuation (algebraMap k M (c - c')) = 1 := by
    have e1 := (W.valuation_le_one_iff _).2 (hk (c - c'))
    have e2 := (W.valuation_le_one_iff _).2 (hk (c - c')⁻¹)
    rw [map_inv₀, map_inv₀] at e2
    have hpos : 0 < W.valuation (algebraMap k M (c - c')) := by
      rw [zero_lt_iff]; intro e
      exact hd ((map_eq_zero_iff _ (algebraMap k M).injective).1 ((Valuation.zero_iff _).1 e))
    exact le_antisymm e1 ((inv_le_one₀ hpos).1 e2)
  have e : algebraMap k M (c - c') = (a - algebraMap k M c') - (a - algebraMap k M c) := by rw [map_sub]; ring
  have h2 : W.valuation (algebraMap k M (c - c')) < 1 := by
    rw [e]; exact lt_of_le_of_lt (W.valuation.map_sub _ _) (max_lt h' h)
  rw [h1] at h2; exact lt_irrefl _ h2

theorem exists_algHom_valuation_sub_lt_one {k M R : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]
    (W : ValuationSubring M) (hk : ∀ c : k, algebraMap k M c ∈ W)
    (hW : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k M c) < 1) (ψ : R →ₐ[k] M) (hψ : ∀ z, ψ z ∈ W) :
    ∃ φ : R →ₐ[k] k, ∀ z, W.valuation (ψ z - algebraMap k M (φ z)) < 1 := by
  choose f hf using fun z => hW (ψ z) (hψ z)
  have hle : ∀ a ∈ W, W.valuation a ≤ 1 := fun a ha => (W.valuation_le_one_iff _).2 ha
  have uq := fun {a : M} {c c' : k} (h : W.valuation (a - algebraMap k M c) < 1)
    (h' : W.valuation (a - algebraMap k M c') < 1) => residue_constant_unique W hk h h'
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, hf⟩
  · refine uq (hf 1) ?_
    rw [map_one, map_one, sub_self, Valuation.map_zero]; exact zero_lt_one
  · intro x y
    refine uq (hf (x * y)) ?_
    have e : ψ (x * y) - algebraMap k M (f x * f y) =
        (ψ x - algebraMap k M (f x)) * ψ y + algebraMap k M (f x) * (ψ y - algebraMap k M (f y)) := by
      rw [map_mul, map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le (hf x) (hle _ (hψ y))
    · rw [Valuation.map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle _ (hk _)) (hf y)
  · refine uq (hf 0) ?_
    rw [map_zero, map_zero, sub_self, Valuation.map_zero]; exact zero_lt_one
  · intro x y
    refine uq (hf (x + y)) ?_
    have e : ψ (x + y) - algebraMap k M (f x + f y) =
        (ψ x - algebraMap k M (f x)) + (ψ y - algebraMap k M (f y)) := by rw [map_add, map_add]; ring
    rw [e]; exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt (hf x) (hf y))
  · intro c
    refine uq (hf (algebraMap k R c)) ?_
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, Valuation.map_zero]; exact zero_lt_one

theorem isTorsionFree_of_field {K M : Type} [Field K] [AddCommGroup M] [Module K M] : Module.IsTorsionFree K M := inferInstance

theorem exists_algHom_adjoin_isAlgebraic {L' K : Type} [Field L'] [Field K] [IsAlgClosed K] [Algebra L' K] (Y : Finset K) :
    ∃ ps : Algebra.adjoin L' (Y : Set K) →ₐ[L'] K, ∀ z, IsAlgebraic L' (ps z) := by
  set B := Algebra.adjoin L' (Y : Set K)
  haveI : Algebra.FiniteType L' B := by
    have h := Subalgebra.fg_adjoin_finset (R := L') Y
    exact (Subalgebra.fg_iff_finiteType B).1 h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  letI : Field (B ⧸ M) := Ideal.Quotient.field M
  haveI : Algebra.FiniteType L' (B ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L' M) (Ideal.Quotient.mkₐ_surjective L' M)
  haveI : Module.Finite L' (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing L' (B ⧸ M)
  haveI : Algebra.IsIntegral L' (B ⧸ M) := Algebra.IsIntegral.of_finite L' _
  haveI : Algebra.IsAlgebraic L' (B ⧸ M) := Algebra.IsIntegral.isAlgebraic
  haveI : Module.IsTorsionFree L' (B ⧸ M) := isTorsionFree_of_field
  haveI : Module.IsTorsionFree L' K := isTorsionFree_of_field
  haveI : IsDomain (B ⧸ M) := Field.isDomain
  let lf : (B ⧸ M) →ₐ[L'] K := IsAlgClosed.lift
  refine ⟨lf.comp (Ideal.Quotient.mkₐ L' M), fun z => ?_⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (Ideal.Quotient.mkₐ L' M z)).algHom lf
end PadicSections.G.LocalCurveModels
