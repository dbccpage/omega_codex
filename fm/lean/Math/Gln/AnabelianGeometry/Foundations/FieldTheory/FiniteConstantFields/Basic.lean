import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ChebotarevStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusCommonPeriod

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

theorem per_dvd {z : RatFuncZModClosure p} {f g : ℕ} (h : ChebotarevFiniteFieldSplit.Orb p f z) (hg : z ^ (p ^ g) = z) : f ∣ g := by
  obtain ⟨hf, hz, hmin⟩ := h
  have key : z ^ (p ^ (g % f)) = z := by
    have e : g = f * (g / f) + g % f := (Nat.div_add_mod g f).symm
    have h1 : z ^ (p ^ (f * (g / f))) = z := FrobeniusPeriodicSubfield.iter p hz _
    have h2 : z ^ (p ^ g) = (z ^ (p ^ (f * (g / f)))) ^ (p ^ (g % f)) := by
      rw [← pow_mul, ← pow_add, ← e]
    rw [h1] at h2
    rw [← h2]; exact hg
  by_contra hnd
  exact hmin (g % f) (Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)))
    (Nat.mod_lt _ (by omega)) key

theorem aeval_mem (k' : Subfield (RatFuncZModClosure p)) {z : RatFuncZModClosure p} (hz : z ∈ k') (g : Polynomial (ZMod p)) :
    aeval z g ∈ k' := by
  refine Polynomial.induction_on g ?_ ?_ ?_
  · intro a
    rw [aeval_C]
    have : algebraMap (ZMod p) (RatFuncZModClosure p) a = ((a.val : ℕ) : RatFuncZModClosure p) := by
      rw [← map_natCast (algebraMap (ZMod p) (RatFuncZModClosure p)), ZMod.natCast_zmod_val]
    rw [this]; exact natCast_mem k' _
  · intro f g hf hg
    rw [map_add]; exact add_mem hf hg
  · intro n a h
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact mul_mem h hz

theorem mem_subfield_of_pow_eq_self_of_orbit (k' : Subfield (RatFuncZModClosure p)) {z : RatFuncZModClosure p} {f : ℕ} (h : ChebotarevFiniteFieldSplit.Orb p f z) (hz : z ∈ k')
    (x : RatFuncZModClosure p) (hx : x ^ (p ^ f) = x) : x ∈ k' := by
  obtain ⟨g, rfl⟩ := ((FiniteFieldFrobeniusOrbit.pow_eq_self_iff_aeval_and_card_roots_PX p h).1 x).mp hx
  exact aeval_mem p k' hz g

theorem eval_frob (P : Polynomial (RatFuncZModClosure p)) (m : ℕ) (hP : ∀ n, P.coeff n ^ (p ^ m) = P.coeff n)
    (x : RatFuncZModClosure p) : (P.eval x) ^ (p ^ m) = P.eval (x ^ (p ^ m)) := by
  have hmap : P.map (iterateFrobenius (RatFuncZModClosure p) p m) = P := by
    ext n; rw [coeff_map, iterateFrobenius_def, hP]
  have h1 : (P.eval x) ^ (p ^ m) =
      iterateFrobenius (RatFuncZModClosure p) p m (P.eval₂ (RingHom.id _) x) := by
    rw [iterateFrobenius_def]; rfl
  rw [h1, Polynomial.hom_eval₂, RingHom.comp_id, ← eval_map, hmap, iterateFrobenius_def]

theorem common_per (S : Finset (RatFuncZModClosure p)) (hS : ∀ x ∈ S, x ∈ kA p) :
    ∃ M, 1 ≤ M ∧ ∀ x ∈ S, x ^ (p ^ M) = x := by
  classical
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _; exact ⟨1, le_rfl, by simp⟩
  · intro a S _ ih hS
    obtain ⟨M, hM, hMS⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    have ha : ∃ n, 1 ≤ n ∧ a ^ (p ^ n) = a := hS a (Finset.mem_insert_self a S)
    obtain ⟨m, hm, ham⟩ := ha
    refine ⟨M * m, FrobeniusPeriodicSubfield.one_le_mul hM hm, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact FrobeniusPeriodicSubfield.pow_dvd p ham (dvd_mul_left _ _)
    · exact FrobeniusPeriodicSubfield.pow_dvd p (hMS x hx) (dvd_mul_right _ _)

end FrobeniusCommonPeriod
end G
end PadicSections
