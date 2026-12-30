import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.Statements
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.CommutativeCharacter

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

namespace StepAbelianizationDivisibility

theorem dvd_of_mul {p : ℕ} [Fact p.Prime] {w m : ℕ} (hwm : w ≤ m) (a : ℤ_[p])
    (h : PadicInt.toZModPow m a * (p : ZMod (p ^ m)) ^ w = 0) :
    ∃ z : ℤ_[p], a = (p : ℤ_[p]) ^ (m - w) * z := by
  have h1 : PadicInt.toZModPow m (a * (p : ℤ_[p]) ^ w) = 0 := by
    rw [map_mul, map_pow, map_natCast]; exact h
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  have hp0 : (p : ℤ_[p]) ^ w ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hm : (p : ℤ_[p]) ^ m = (p : ℤ_[p]) ^ (m - w) * (p : ℤ_[p]) ^ w := by
    rw [← pow_add, Nat.sub_add_cancel hwm]
  apply mul_right_cancel₀ hp0
  rw [hc, hm]
  ring

theorem snd_eq {N : ℕ} (t c : ZMod N)
    (h : (algebraMap (ZMod N) (DualNumber (ZMod N)) t) *
      ((algebraMap (ZMod N) (DualNumber (ZMod N)) c) * DualNumber.eps) = 0) : t * c = 0 := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [DualNumber.snd_mul, TrivSqZeroExt.algebraMap_eq_inl] using this

end StepAbelianizationDivisibility

theorem stepAbelianizationDvd_holds : StepAbelianizationDvd := by
  intro p _ hp5 g F _ _ x hF ab hab hadd hx w m hw hwm f hf i
  have hp3 : 3 ≤ p := by omega
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hn : (p : DualNumber (ZMod (p ^ m))) ^ m = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ m)) (DualNumber (ZMod (p ^ m)))),
      ZMod.natCast_self, map_zero]
  obtain ⟨φ, hφ⟩ := SurfaceMagnusMaps.exists_good p hw x hF m
  have h1 : φ f = 1 := by
    have h := hf
    rw [SurfaceMagnusMaps.step_eq p x hF m φ hφ, MonoidHom.mem_ker] at h
    exact h
  have e := WordRingCharacter.chi_phi hp3 hn (by omega) hw
    (Pi.single i (DualNumber.eps : DualNumber (ZMod (p ^ m)))) x hF ab hab hadd hx φ hφ f
  rw [h1, Units.val_one, map_one, Finset.prod_eq_single i (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, mul_zero, add_zero, one_pow])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same,
    SquareZeroPowers.pow_sq0 _ (by rw [mul_mul_mul_comm, DualNumber.eps_mul_eps, mul_zero])] at e
  have e2 : ((PadicInt.toZModPow m (ab f i)).val : DualNumber (ZMod (p ^ m))) *
      ((p : DualNumber (ZMod (p ^ m))) ^ w * DualNumber.eps) = 0 := by
    linear_combination -e
  apply StepAbelianizationDivisibility.dvd_of_mul hwm
  apply StepAbelianizationDivisibility.snd_eq
  rw [← map_natCast (algebraMap (ZMod (p ^ m)) (DualNumber (ZMod (p ^ m)))),
    ZMod.natCast_zmod_val, ← map_natCast (algebraMap (ZMod (p ^ m)) (DualNumber (ZMod (p ^ m)))) p,
    ← map_pow] at e2
  exact e2

end MagnusRankThree
end PadicSections
