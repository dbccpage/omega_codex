import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

namespace PadicSections
namespace G
namespace FrobeniusPeriodDegree

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

theorem exists_c {r : ℕ} (hr : r.Prime) : ∃ c : HE.Cl K, c ^ (p ^ r) = c ∧ c ^ p ≠ c := by
  have hp : p.Prime := Fact.out
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
  have hcast : ((p ^ r - 1 : ℕ) : HE.Cl K) = -1 := by
    rw [Nat.cast_sub h1, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hr.ne_zero, Nat.cast_one,
      zero_sub]
  have : NeZero ((p ^ r - 1 : ℕ) : HE.Cl K) := ⟨by rw [hcast]; exact neg_ne_zero.2 one_ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) (p ^ r - 1)
  have hq : 0 < p ^ r - 1 := by
    have : p ^ 1 < p ^ r := Nat.pow_lt_pow_right hp.one_lt hr.one_lt
    rw [pow_one] at this
    exact Nat.sub_pos_of_lt (lt_of_le_of_lt hp.one_lt.le this)
  have hz0 : ζ ≠ 0 := hζ.ne_zero hq.ne'
  refine ⟨ζ, ?_, ?_⟩
  · have : p ^ r = (p ^ r - 1) + 1 := by omega
    rw [this, pow_succ, hζ.pow_eq_one, one_mul]
  · intro h
    have hp1 : ζ ^ (p - 1) = 1 := by
      have : ζ ^ (p - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, h, one_mul]
      exact mul_right_cancel₀ hz0 this
    have hd := hζ.dvd_of_pow_eq_one _ hp1
    have hle := Nat.le_of_dvd (by have := hp.one_lt; omega) hd
    have : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr.two_le
    have : p < p ^ 2 := by nlinarith [hp.one_lt]
    have := hp.one_lt
    generalize p ^ r = A at *
    generalize p ^ 2 = B at *
    omega

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem iter_eq (c : HE.Cl K) (j : ℕ) : (fun x : HE.Cl K => x ^ p)^[j] c = c ^ (p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]

theorem deg_frob {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {n : ℕ} (hF : HE.Fr p g u n)
    {a : ProfiniteInteger} (hD : HE.CDegIs p g a) {r : ℕ} (hr : r.Prime) :
    a.1 ⟨r, hr.pos⟩ = (n : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨c, hc, hcp⟩ := exists_c (K := K) p hr
  have hck : c ∈ HE.kSet (K := K) p := ⟨r, hr.one_le, hc⟩
  have e1 := hD ⟨r, hr.pos⟩ c hck hc
  have e2 := HE.frobenius_eq_pow_on_kSet p hF hck
  set f : HE.Cl K → HE.Cl K := fun x => x ^ p with hf
  have hmp : Function.minimalPeriod f c = r := by
    apply Function.minimalPeriod_eq_prime
    · show f^[r] c = c
      rw [iter_eq]; exact hc
    · exact hcp
  set v := (a.1 ⟨r, hr.pos⟩).val with hv
  have hfe : f^[n] c = f^[v] c := by
    rw [iter_eq, iter_eq, ← e2]; exact e1
  rw [← Function.iterate_mod_minimalPeriod_eq (n := n),
    ← Function.iterate_mod_minimalPeriod_eq (n := v), hmp] at hfe
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := c)
  rw [hmp] at hinj
  have hmod : n % r = v % r :=
    hinj (Set.mem_Iio.2 (Nat.mod_lt _ hr.pos)) (Set.mem_Iio.2 (Nat.mod_lt _ hr.pos)) hfe
  have : (v : ZMod r) = a.1 ⟨r, hr.pos⟩ := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    exact ZMod.natCast_zmod_val (n := r) _
  rw [← this]
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).2 hmod).symm

end FrobeniusPeriodDegree
end G
end PadicSections
