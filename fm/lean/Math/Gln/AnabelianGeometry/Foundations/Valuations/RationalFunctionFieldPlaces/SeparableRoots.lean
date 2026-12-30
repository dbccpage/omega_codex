import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparablePolynomial

noncomputable section

namespace PadicSections
namespace G
namespace SeparableRootExtension

open Polynomial HE LineArithmeticStep ConstantResidueUnique PolynomialResidueEval SeparableGeneratorBezout

variable (p : ℕ) [Fact p.Prime]

local notation "E" => separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p)

theorem mk_L (S : Finset (RatFuncZModClosure p)) (hS : ∀ x ∈ S, x ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p)) :
    ∃ L : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p), FiniteDimensional (RatFunc (ZMod p)) L ∧
      IsGalois (RatFunc (ZMod p)) L ∧ ∀ x ∈ S, x ∈ L := by
  classical
  set Es := separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p)
  set S' : Set Es := {z | (z : RatFuncZModClosure p) ∈ S}
  have hS'fin : S'.Finite := by
    refine (S.finite_toSet.preimage ?_)
    exact Subtype.val_injective.injOn
  set A := IntermediateField.adjoin (RatFunc (ZMod p)) S'
  have hfin : FiniteDimensional (RatFunc (ZMod p)) A := by
    haveI : Finite S' := hS'fin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set L' := IntermediateField.normalClosure (RatFunc (ZMod p)) A Es
  have hG : IsGalois (RatFunc (ZMod p)) L' := inferInstance
  have hF : FiniteDimensional (RatFunc (ZMod p)) L' := inferInstance
  set e := IntermediateField.equivMap L' Es.val
  refine ⟨L'.map Es.val, LinearEquiv.finiteDimensional e.toLinearEquiv,
    IsGalois.of_algEquiv e, fun x hx => ?_⟩
  have hxE : (⟨x, hS x hx⟩ : Es) ∈ L' :=
    (IntermediateField.le_normalClosure A) (IntermediateField.subset_adjoin _ _ (show
      (⟨x, hS x hx⟩ : Es) ∈ S' from hx))
  exact ⟨_, hxE, rfl⟩

theorem sep_of_pow (n : ℕ) (hn : ¬ p ∣ n) {x c : RatFuncZModClosure p} (hc : c ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p))
    (hc0 : c ≠ 0) (hx : x ^ n = c) : x ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) := by
  set Es := separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p)
  have hsep : (X ^ n - Polynomial.C (⟨c, hc⟩ : Es)).Separable :=
    Polynomial.separable_X_pow_sub_C' p n _ hn (by
      intro h; apply hc0; exact congrArg Subtype.val h)
  have hroot : aeval x (X ^ n - Polynomial.C (⟨c, hc⟩ : Es)) = 0 := by
    simp [hx]
  have h1 : IsSeparable Es x := hsep.of_dvd (minpoly.dvd Es x hroot)
  exact mem_separableClosure_iff.mpr (IsSeparable.of_algebra_isSeparable_of_isSeparable _ h1)

theorem mem_separableClosure_of_mem_kF {x : RatFuncZModClosure p} (hx : x ∈ kF p) : x ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) := by
  obtain ⟨n, hn, h⟩ := hx
  have hs : (X ^ (p ^ n) - X : Polynomial (RatFunc (ZMod p))).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  have hr : aeval x (X ^ (p ^ n) - X : Polynomial (RatFunc (ZMod p))) = 0 := by simp [h]
  exact mem_separableClosure_iff.mpr (hs.of_dvd (minpoly.dvd _ x hr))

theorem alg_sep (z : RatFunc (ZMod p)) :
    algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) z ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) :=
  IntermediateField.algebraMap_mem _ z

theorem root_sep (d : SeparablePolynomialData p) {ρ : RatFuncZModClosure p} (hρ : ρ ∈ d.R) :
    ρ ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) := by
  set K := RatFunc (ZMod p)
  set φ := algebraMap (Polynomial (ZMod p)) K
  set FK := d.F.map φ
  have hD : φ d.D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr d.D0
  have hbez := congrArg (Polynomial.map φ) d.bez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at hbez
  have hsep : FK.Separable := by
    refine ⟨C (φ d.D)⁻¹ * d.A.map φ, C (φ d.D)⁻¹ * d.B.map φ, ?_⟩
    have : C (φ d.D)⁻¹ * d.A.map φ * FK + C (φ d.D)⁻¹ * d.B.map φ * derivative FK =
        C (φ d.D)⁻¹ * (d.A.map φ * FK + d.B.map φ * derivative FK) := by ring
    rw [this, hbez, ← map_mul, inv_mul_cancel₀ hD, map_one]
  have hr : aeval ρ FK = 0 := by
    have h0 : (d.F.map (aX p)).eval ρ = 0 := by
      rw [d.split, Polynomial.eval_multiset_prod]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨ρ, hρ, rfl⟩,
        by simp⟩)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq,
      ← Polynomial.eval_map]
    exact h0
  exact mem_separableClosure_iff.mpr (hsep.of_dvd (minpoly.dvd _ ρ hr))

end SeparableRootExtension
end G
end PadicSections
