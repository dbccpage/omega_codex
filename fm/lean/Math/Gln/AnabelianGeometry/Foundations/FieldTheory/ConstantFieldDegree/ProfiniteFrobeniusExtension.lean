import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobenius

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace ProfiniteFrobeniusExtension

open ProfiniteFrobeniusOnConstants

variable (p : ℕ) [Fact p.Prime]

abbrev PrimeRatFuncField : Type := RatFunc (ZMod p)

abbrev LL : Type := AlgebraicClosure (PrimeRatFuncField p)

def FunctionFieldClosureCopy : Type := LL p

instance : Field (FunctionFieldClosureCopy p) := inferInstanceAs (Field (LL p))

instance : IsAlgClosed (FunctionFieldClosureCopy p) := inferInstanceAs (IsAlgClosed (LL p))

def xL : LL p := algebraMap (PrimeRatFuncField p) (LL p) RatFunc.X

theorem zmod_mem (x : ZMod p) : algebraMap (ZMod p) (LL p) x ∈ kF (L := LL p) p :=
  ⟨1, le_rfl, by rw [pow_one, ← map_pow, ZMod.pow_card]⟩

def kI : IntermediateField (ZMod p) (LL p) :=
  (kF (L := LL p) p).toIntermediateField (zmod_mem p)

theorem isAlgebraic_constants_zmod : Algebra.IsAlgebraic (ZMod p) (kI p) := by
  refine ⟨fun x => IntermediateField.isAlgebraic_iff.2 ?_⟩
  obtain ⟨n, hn, hx⟩ : ∃ n : ℕ, 1 ≤ n ∧ (x : LL p) ^ (p ^ n) = x := x.2
  refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (by omega)
    (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hx]

theorem transcendental_zmod_xL : Transcendental (ZMod p) (xL p) :=
  (transcendental_algebraMap_iff (algebraMap (PrimeRatFuncField p) (LL p)).injective).2 RatFunc.transcendental_X

theorem transcendental_kI_xL : Transcendental (kI p) (xL p) := by
  haveI := isAlgebraic_constants_zmod p
  intro h
  exact transcendental_zmod_xL p (h.restrictScalars (ZMod p))

def constantPolynomialEval : (kI p)[X] →+* LL p := (aeval (xL p)).toRingHom

theorem constantPolynomialEval_injective : Function.Injective (constantPolynomialEval p) :=
  transcendental_iff_injective.1 (transcendental_kI_xL p)

def profiniteFrobeniusHom (a : ProfiniteInteger) : kI p →+* kI p where
  toFun x := ⟨profiniteFrobeniusPow p a (x : LL p), profiniteFrobeniusPow_mem p a x.2⟩
  map_one' := Subtype.ext (congrArg Subtype.val (map_one (sig (L := LL p) p a)))
  map_mul' x y := Subtype.ext (congrArg Subtype.val (map_mul (sig (L := LL p) p a) ⟨x, x.2⟩ ⟨y, y.2⟩))
  map_zero' := Subtype.ext (congrArg Subtype.val (map_zero (sig (L := LL p) p a)))
  map_add' x y := Subtype.ext (congrArg Subtype.val (map_add (sig (L := LL p) p a) ⟨x, x.2⟩ ⟨y, y.2⟩))

theorem profiniteFrobeniusHom_val (a : ProfiniteInteger) (x : kI p) : ((profiniteFrobeniusHom p a x : kI p) : LL p) = profiniteFrobeniusPow p a (x : LL p) := rfl

def twistedPolynomialEval (a : ProfiniteInteger) : (kI p)[X] →+* LL p := (constantPolynomialEval p).comp (mapRingHom (profiniteFrobeniusHom p a))

theorem twistedPolynomialEval_injective (a : ProfiniteInteger) : Function.Injective (twistedPolynomialEval p a) :=
  (constantPolynomialEval_injective p).comp (Polynomial.map_injective _ (profiniteFrobeniusHom p a).injective)

def iota : (ZMod p)[X] →+* (kI p)[X] := mapRingHom (algebraMap (ZMod p) (kI p))

theorem iota_inj : Function.Injective (iota p) :=
  Polynomial.map_injective _ (algebraMap (ZMod p) (kI p)).injective

end ProfiniteFrobeniusExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProfiniteFrobeniusExtension

open ProfiniteFrobeniusOnConstants

variable (p : ℕ) [Fact p.Prime]

theorem constantPolynomialEval_comp_iota : (constantPolynomialEval p).comp (iota p) = algebraMap (ZMod p)[X] (LL p) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, iota, constantPolynomialEval, coe_mapRingHom, map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
    rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (LL p),
      ← IsScalarTower.algebraMap_apply (ZMod p) (kI p) (LL p)]
  · simp only [RingHom.comp_apply, iota, constantPolynomialEval, coe_mapRingHom, map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, xL]
    rw [IsScalarTower.algebraMap_apply (ZMod p)[X] (PrimeRatFuncField p) (LL p), RatFunc.algebraMap_X]

theorem twistedPolynomialEval_iota (a : ProfiniteInteger) (P : (ZMod p)[X]) : twistedPolynomialEval p a (iota p P) = constantPolynomialEval p (iota p P) := by
  have h : (profiniteFrobeniusHom p a).comp (algebraMap (ZMod p) (kI p)) = algebraMap (ZMod p) (kI p) :=
    RingHom.ext_zmod _ _
  simp only [twistedPolynomialEval, RingHom.comp_apply, iota, coe_mapRingHom, Polynomial.map_map, h]

theorem alg1 :
    letI : Algebra (kI p)[X] (LL p) := (constantPolynomialEval p).toAlgebra
    Algebra.IsAlgebraic (kI p)[X] (LL p) := by
  letI : Algebra (kI p)[X] (LL p) := (constantPolynomialEval p).toAlgebra
  refine ⟨fun y => ?_⟩
  have hF : IsAlgebraic (PrimeRatFuncField p) y := Algebra.IsAlgebraic.isAlgebraic y
  obtain ⟨P, hP, hy⟩ := (IsFractionRing.isAlgebraic_iff (ZMod p)[X] (PrimeRatFuncField p) (LL p)).2 hF
  refine ⟨P.map (iota p), fun h0 => hP ?_, ?_⟩
  · exact Polynomial.map_injective _ (iota_inj p) (by rw [h0, Polynomial.map_zero])
  · rw [aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra, constantPolynomialEval_comp_iota, ← aeval_def, hy]

theorem exists_psi (a : ProfiniteInteger) : ∃ ψ : LL p →+* LL p, ∀ r, ψ (constantPolynomialEval p r) = twistedPolynomialEval p a r := by
  letI : Algebra (kI p)[X] (LL p) := (constantPolynomialEval p).toAlgebra
  letI : Algebra (kI p)[X] (FunctionFieldClosureCopy p) := (show (kI p)[X] →+* FunctionFieldClosureCopy p from twistedPolynomialEval p a).toAlgebra
  have : Module.IsTorsionFree (kI p)[X] (LL p) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (constantPolynomialEval_injective p)
  have : Module.IsTorsionFree (kI p)[X] (FunctionFieldClosureCopy p) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (twistedPolynomialEval_injective p a)
  have : Algebra.IsAlgebraic (kI p)[X] (LL p) := alg1 p
  let f : LL p →ₐ[(kI p)[X]] FunctionFieldClosureCopy p := IsAlgClosed.lift
  exact ⟨(show LL p →+* LL p from f.toRingHom), fun r => f.commutes r⟩

theorem psi_fix (a : ProfiniteInteger) (ψ : LL p →+* LL p) (hψ : ∀ r, ψ (constantPolynomialEval p r) = twistedPolynomialEval p a r)
    (f : PrimeRatFuncField p) : ψ (algebraMap (PrimeRatFuncField p) (LL p) f) = algebraMap (PrimeRatFuncField p) (LL p) f := by
  have h : ψ.comp (algebraMap (PrimeRatFuncField p) (LL p)) = algebraMap (PrimeRatFuncField p) (LL p) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (ZMod p)[X])
    refine RingHom.ext fun P => ?_
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, ← constantPolynomialEval_comp_iota, RingHom.comp_apply, hψ, twistedPolynomialEval_iota]
  exact congrArg (fun g : PrimeRatFuncField p →+* LL p => g f) h

theorem psi_deg (a : ProfiniteInteger) (ψ : LL p →+* LL p) (hψ : ∀ r, ψ (constantPolynomialEval p r) = twistedPolynomialEval p a r)
    (c : LL p) (hc : c ∈ kF (L := LL p) p) (n : ℕ+) (hn : c ^ (p ^ (n : ℕ)) = c) :
    ψ c = c ^ (p ^ (a.1 n).val) := by
  have h1 : constantPolynomialEval p (C (⟨c, hc⟩ : kI p)) = c := by simp [constantPolynomialEval]
  have h2 := hψ (C (⟨c, hc⟩ : kI p))
  rw [h1] at h2
  rw [h2]
  simp only [twistedPolynomialEval, constantPolynomialEval, RingHom.comp_apply, coe_mapRingHom, map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_C, IntermediateField.algebraMap_apply, profiniteFrobeniusHom_val]
  exact profiniteFrobeniusPow_eq_pow p a n hn

end ProfiniteFrobeniusExtension
end G
end PadicSections
