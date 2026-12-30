import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem piE_add_eq_mul (pi : B.HPlace ka K → Kˣ) (D D' : B.HDiv ka K) :
    piE pi (D + D') = piE pi D * piE pi D' := by
  apply Subtype.ext; funext w
  simp [piE, zpow_add]

theorem piE_zero_eq_one (pi : B.HPlace ka K → Kˣ) : piE pi (0 : B.HDiv ka K) = 1 := by
  apply Subtype.ext; funext w
  simp [piE]

theorem piE_single_eq_zpow (pi : B.HPlace ka K → Kˣ) (v : B.HPlace ka K) (b : ℤ) :
    piE pi (Finsupp.single v b) = piE pi (Finsupp.single v 1) ^ b := by
  apply Subtype.ext; funext w
  by_cases h : w = v
  · subst h; simp [piE]
  · simp [piE, Finsupp.single_apply, Ne.symm h]

theorem character_piE_eq_finsupp_prod {R : Type} [CommMonoid R] (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ)
    (D : B.HDiv ka K) :
    ch (piE pi D) = D.prod fun v k => ch (piE pi (Finsupp.single v 1)) ^ k := by
  induction D using Finsupp.induction with
  | zero => simp [piE_zero_eq_one]
  | single_add a b D ha hb ih =>
    rw [piE_add_eq_mul, map_mul, ih, Finsupp.prod_add_index (fun _ _ => zpow_zero _)
      (fun _ _ _ _ => zpow_add _ _ _), Finsupp.prod_single_index (zpow_zero _),
      piE_single_eq_zpow, map_zpow]

theorem completeHomogeneous_zero {R : Type} [CommRing R] (A : Multiset R) : hC A 0 = 1 := by
  unfold hC
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
  simp

theorem hC_scale {R : Type} [CommRing R] (A : Multiset R) (c : R) (k : ℕ) :
    hC (A.map fun a => a * c) k = c ^ k * hC A k := by
  unfold hC
  have e : ((A.map fun a => a * c).map fun a => PowerSeries.mk fun n => a ^ n) =
      (A.map fun a => PowerSeries.mk fun n => a ^ n).map (PowerSeries.rescale c) := by
    rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a _
    ext n
    simp [PowerSeries.coeff_rescale, mul_pow, mul_comm]
  rw [e, ← map_multiset_prod, PowerSeries.coeff_rescale]

theorem multisetPowerSum_map_mul {R : Type} [CommRing R] (A : Multiset R) (c : R) (k : ℕ) :
    ps (A.map fun a => a * c) k = c ^ k * ps A k := by
  unfold ps
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a _
  simp [mul_pow, mul_comm]

theorem one_le_place_deg₂ (hP : DivisorPlaceFiniteness ka K) (x : B.HPlace ka K) : 1 ≤ x.deg := by
  by_contra h
  have h0 : x.deg = 0 := by omega
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Finsupp.single x (k : ℤ))
    (s := {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = 0})
  · intro a b hab
    have := congrArg (fun E : B.HDiv ka K => E x) hab
    simpa using this
  · intro k
    refine ⟨?_, ?_⟩
    · intro v; by_cases hv : v = x
      · subst hv; simp
      · simp [Ne.symm hv]
    · simp [B.HDiv.deg, h0]
  · exact hP.1 0

end FunctionFieldLFunctionRoots
end G
end PadicSections
