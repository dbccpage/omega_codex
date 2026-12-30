import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithmFrobeniusStatements

open Polynomial

namespace PadicSections
namespace B
namespace PFrob

variable {p : ℕ} [hp : Fact p.Prime]

instance torsionFree : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r m h
  rw [Algebra.smul_def, mul_eq_zero] at h
  refine h.imp_left fun h => ?_
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p)] at h
  exact IsFractionRing.injective ℤ_[p] ℚ_[p]
    ((algebraMap ℚ_[p] (PadicAlgCl p)).injective (h.trans (map_zero _).symm))

theorem isIntegral_of_pow {n : ℕ} (hn : 0 < n) {z : PadicAlgCl p} (hz : z ^ n = 1) :
    IsIntegral ℤ_[p] z :=
  ⟨X ^ n - 1, monic_X_pow_sub_C 1 (by omega), by simp [eval₂_sub, hz]⟩

theorem minpoly_dvd {n : ℕ} (hn : 0 < n) {z : PadicAlgCl p} (hz : z ^ n = 1) :
    minpoly ℤ_[p] z ∣ X ^ n - 1 :=
  minpoly.isIntegrallyClosed_dvd (isIntegral_of_pow hn hz) (by simp [hz])

theorem squarefree_mod {n : ℕ} (hdiv : ¬p ∣ n) : Squarefree (X ^ n - 1 : (ZMod p)[X]) :=
  (separable_X_pow_sub_C 1 (fun h => hdiv ((ZMod.natCast_eq_zero_iff n p).1 h))
    one_ne_zero).squarefree

theorem minpoly_dvd_expand {n : ℕ} (hn : 0 < n) {z : PadicAlgCl p} (hz : z ^ n = 1) :
    minpoly ℤ_[p] z ∣ expand ℤ_[p] p (minpoly ℤ_[p] (z ^ p)) := by
  refine minpoly.isIntegrallyClosed_dvd (isIntegral_of_pow hn hz) ?_
  rw [aeval_def, coe_expand, ← comp, eval₂_eq_eval_map, map_comp, Polynomial.map_pow, map_X,
    eval_comp, eval_X_pow, ← eval₂_eq_eval_map, ← aeval_def]
  exact minpoly.aeval _ _

theorem map_minpoly_dvd {n : ℕ} (hn : 0 < n) (hdiv : ¬p ∣ n) {z : PadicAlgCl p}
    (hz : z ^ n = 1) :
    map PadicInt.toZMod (minpoly ℤ_[p] z) ∣ map PadicInt.toZMod (minpoly ℤ_[p] (z ^ p)) := by
  have hsq : Squarefree (map PadicInt.toZMod (minpoly ℤ_[p] z)) := by
    refine (squarefree_mod hdiv).squarefree_of_dvd ?_
    have := _root_.map_dvd (mapRingHom (PadicInt.toZMod (p := p))) (minpoly_dvd hn hz)
    simpa using this
  refine hsq.isRadical p _ ?_
  rw [← ZMod.expand_card, ← map_expand]
  exact _root_.map_dvd (mapRingHom (PadicInt.toZMod (p := p))) (minpoly_dvd_expand hn hz)

theorem minpoly_eq_pow {n : ℕ} (hn : 0 < n) (hdiv : ¬p ∣ n) {z : PadicAlgCl p}
    (hz : IsPrimitiveRoot z n) :
    minpoly ℤ_[p] z = minpoly ℤ_[p] (z ^ p) := by
  by_contra hdiff
  have hz1 : z ^ n = 1 := hz.pow_eq_one
  have hzp1 : (z ^ p) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz1, one_pow]
  set P := minpoly ℤ_[p] z with hPdef
  set Q := minpoly ℤ_[p] (z ^ p) with hQdef
  have hPi := isIntegral_of_pow hn hz1
  have hQi := isIntegral_of_pow hn hzp1
  have Pmonic : P.Monic := minpoly.monic hPi
  have Qmonic : Q.Monic := minpoly.monic hQi
  have Pirr : Irreducible P := minpoly.irreducible hPi
  have Qirr : Irreducible Q := minpoly.irreducible hQi
  obtain ⟨T, hT⟩ := minpoly_dvd hn hzp1
  have hPT : P ∣ Q * T := hT ▸ minpoly_dvd hn hz1
  have hPQ : ¬ P ∣ Q := fun h =>
    hdiff (eq_of_monic_of_associated Pmonic Qmonic (associated_of_dvd_dvd h (Pirr.dvd_symm Qirr h)))
  obtain ⟨U, hU⟩ := (Pirr.prime.dvd_or_dvd hPT).resolve_left hPQ
  obtain ⟨R, hR⟩ := map_minpoly_dvd hn hdiv hz1
  have hsq := squarefree_mod (n := n) hdiv
  have hmap := congrArg (map (PadicInt.toZMod (p := p))) hT
  rw [hU, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_mul, hR] at hmap
  have hunit : IsUnit (map (PadicInt.toZMod (p := p)) P) := hsq _ ⟨R * map PadicInt.toZMod U, by
    rw [hmap]; ring⟩
  have hdeg := natDegree_eq_zero_of_isUnit hunit
  rw [Pmonic.natDegree_map] at hdeg
  exact (minpoly.natDegree_pos hPi).ne' hdeg

end PFrob

theorem cyclotomicFrobeniusExtension_holds : CyclotomicFrobeniusExtension := by
  intro p _ n hcop
  have hpp : p.Prime := Fact.out
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hcop; exact absurd hcop hpp.one_lt.ne'
    · exact h
  have hdiv : ¬p ∣ n := (Nat.Prime.coprime_iff_not_dvd hpp).1 hcop.symm
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : PadicAlgCl p) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  have hz1 : ζ ^ n = 1 := hζ.pow_eq_one
  have hzp1 : (ζ ^ p) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz1, one_pow]
  have hmin : minpoly ℚ_[p] (ζ ^ p) = minpoly ℚ_[p] ζ := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] (PFrob.isIntegral_of_pow hn hzp1),
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] (PFrob.isIntegral_of_pow hn hz1),
      PFrob.minpoly_eq_pow hn hdiv hζ]
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ_[p]) (E := PadicAlgCl p)).1 hmin
  refine ⟨τ, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  have hτ' : τ ζ = ζ ^ p := hτ
  rw [map_pow, hτ', ← pow_mul, ← pow_mul, mul_comm]

end B
end PadicSections
