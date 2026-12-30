import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantCompositum

open Polynomial HE ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

def kI : IntermediateField (ZMod p) (RatFuncZModClosure p) :=
  { (kF p) with
    algebraMap_mem' := fun r => ⟨1, le_rfl, by rw [pow_one, ← map_pow, ZMod.pow_card]⟩ }

def constantsToIntermediateField₂ : kF p →+* kI p where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isAlgebraic_kI : Algebra.IsAlgebraic (ZMod p) (kI p) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨n, hn, h⟩ := x.2
  refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (by omega)
    (Fact.out : p.Prime).one_lt, ?_⟩
  apply Subtype.ext
  simp only [map_sub, map_pow, aeval_X]
  simp [h]

theorem transcendental_cX : Transcendental (kI p) (cX p) := by
  have h0 : Transcendental (ZMod p) (cX p) := by
    unfold cX
    exact (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective).mpr
      (RatFunc.transcendental_X (K := ZMod p))
  have := isAlgebraic_kI p
  exact (Algebra.IsAlgebraic.transcendental_iff (ZMod p) (kI p)).mp h0

theorem ev_ne {P : Polynomial (kF p)} (hP : P ≠ 0) : P.eval₂ (kF p).subtype (cX p) ≠ 0 := by
  intro h
  apply transcendental_cX p
  refine ⟨P.map (constantsToIntermediateField₂ p), fun h0 => hP (Polynomial.map_injective (constantsToIntermediateField₂ p) (constantsToIntermediateField₂ p).injective
    (by rw [h0, Polynomial.map_zero])), ?_⟩
  rw [aeval_def, eval₂_map]
  exact h

def psi : RatFunc (kF p) →+* RatFuncZModClosure p :=
  RatFunc.liftRingHom (eval₂RingHom (kF p).subtype (cX p)) (by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact ev_ne p (nonZeroDivisors.ne_zero hP))

theorem psi_div (P Q : Polynomial (kF p)) :
    psi p (algebraMap _ _ P / algebraMap _ _ Q) =
      P.eval₂ (kF p).subtype (cX p) / Q.eval₂ (kF p).subtype (cX p) :=
  RatFunc.liftRingHom_apply_div _ _ P Q

theorem psi_alg (P : Polynomial (kF p)) :
    psi p (algebraMap _ _ P) = P.eval₂ (kF p).subtype (cX p) := by
  have h := psi_div p P 1
  rw [map_one, div_one, eval₂_one, div_one] at h
  exact h

theorem hcomp : (eval₂RingHom (kF p).subtype (cX p)).comp (mapRingHom (ιp p)) =
    algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, coe_eval₂RingHom,
      Polynomial.eval₂_C]
    rw [← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (ZMod p) (Polynomial (ZMod p)) (RatFuncZModClosure p)]
    rfl
  · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X, coe_eval₂RingHom,
      Polynomial.eval₂_X]
    rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p),
      RatFunc.algebraMap_X]
    rfl

theorem range_K (f : RatFunc (ZMod p)) :
    algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) f ∈ (psi p).fieldRange := by
  refine ⟨algebraMap _ _ (f.num.map (ιp p)) / algebraMap _ _ (f.denom.map (ιp p)), ?_⟩
  rw [psi_div]
  have e1 := congrArg (fun φ => φ f.num) (hcomp p)
  have e2 := congrArg (fun φ => φ f.denom) (hcomp p)
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at e1 e2
  rw [e1, e2, ← RatFunc.num_div_denom f, map_div₀,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, RatFunc.num_div_denom]

theorem mem_fieldRange_psi_of_mem_kF {c : RatFuncZModClosure p} (hc : c ∈ kF p) : c ∈ (psi p).fieldRange :=
  ⟨algebraMap (Polynomial (kF p)) (RatFunc (kF p)) (C (⟨c, hc⟩ : kF p)), by rw [psi_alg, eval₂_C]; rfl⟩

def RationalFunctionImage : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p) :=
  { (psi p).fieldRange with algebraMap_mem' := range_K p }

end KummerConstantCompositum
end G
end PadicSections
