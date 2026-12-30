import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits

noncomputable section

namespace PadicSections
namespace G
namespace FixedUnitsGenerator

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

def frobeniusFixedUnits (M : ℕ) : Subgroup (RatFuncZModClosure p)ˣ where
  carrier := {u | (u : RatFuncZModClosure p) ^ (p ^ M) = u}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_pow] at *
    rw [ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, inv_pow] at *
    rw [ha]

theorem finite_frobeniusFixedUnits {M : ℕ} (hM : 1 ≤ M) : Finite (frobeniusFixedUnits p M) := by
  classical
  refine Finite.of_injective (β := (FiniteFieldFrobeniusOrbit.FrobeniusFixedPointPolynomial p M).roots.toFinset)
    (fun u => ⟨((u : (RatFuncZModClosure p)ˣ) : RatFuncZModClosure p), (FiniteFieldFrobeniusOrbit.mem_roots_PX_iff p hM _).mpr u.2⟩) ?_
  intro a b h
  apply Subtype.ext
  apply Units.ext
  simpa using congrArg Subtype.val h

theorem exists_gen {M : ℕ} (hM : 1 ≤ M) : ∃ δ : RatFuncZModClosure p, δ ^ (p ^ M) = δ ∧
    ∀ x : RatFuncZModClosure p, x ^ (p ^ M) = x → x ≠ 0 → ∃ k : ℕ, x = δ ^ k := by
  have := finite_frobeniusFixedUnits p hM
  have : IsCyclic (frobeniusFixedUnits p M) :=
    isCyclic_of_injective_ringHom ((Units.coeHom (RatFuncZModClosure p)).comp (frobeniusFixedUnits p M).subtype) (by
      intro a b h
      apply Subtype.ext
      apply Units.ext
      simpa using h)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := frobeniusFixedUnits p M)
  refine ⟨((g : (RatFuncZModClosure p)ˣ) : RatFuncZModClosure p), g.2, fun x hx h0 => ?_⟩
  let u : frobeniusFixedUnits p M := ⟨Units.mk0 x h0, by show ((Units.mk0 x h0 : (RatFuncZModClosure p)ˣ) : RatFuncZModClosure p) ^ (p ^ M) = ((Units.mk0 x h0 : (RatFuncZModClosure p)ˣ) : RatFuncZModClosure p); exact hx⟩
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr (hg u)
  refine ⟨k, ?_⟩
  have := congrArg (fun v : frobeniusFixedUnits p M => ((v : (RatFuncZModClosure p)ˣ) : RatFuncZModClosure p)) hk
  simpa [u] using this.symm

end FixedUnitsGenerator
end G
end PadicSections
