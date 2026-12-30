import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModularCurveX0
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModularFunctionField
import Mathlib.RingTheory.Algebraic.Basic
section
namespace FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand

noncomputable section

open scoped PowerSeries.WithPiTopology
open PowerSeries HahnSeries

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_single ofPowerSeries_coeff_of_neg"
p2m_open "ModularCurve"

namespace CharL

section LaurentMap

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def laurentMap (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one (R := R) (S := S) f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (R := R) (S := S) f.toNonUnitalRingHom
  map_zero' := by
    ext k
    show f ((0 : LaurentSeries R).coeff k) = (0 : LaurentSeries S).coeff k
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_zero, map_zero]
  map_add' x y := by
    ext k
    show f ((x + y).coeff k) = (x.map f + y.map f).coeff k
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, map_add]
    rfl

theorem laurentMap_apply (f : R →+* S) (x : LaurentSeries R) : laurentMap f x = x.map f := rfl

@[scoped simp]
theorem laurentMap_coeff (f : R →+* S) (x : LaurentSeries R) (k : ℤ) :
    (laurentMap f x).coeff k = f (x.coeff k) := rfl

@[scoped simp]
theorem laurentMap_single (f : R →+* S) (k : ℤ) (r : R) :
    laurentMap f (HahnSeries.single k r) = HahnSeries.single k (f r) := by
  ext g
  rw [laurentMap_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single, apply_ite f,
    map_zero]

theorem laurentMap_ofPowerSeries (f : R →+* S) (p : PowerSeries R) :
    laurentMap f (HahnSeries.ofPowerSeries ℤ R p) =
      HahnSeries.ofPowerSeries ℤ S (p.map f) := by
  ext k
  rw [laurentMap_coeff]
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]
  · rw [ofPowerSeries_coeff_of_neg _ hk, ofPowerSeries_coeff_of_neg _ hk, map_zero]

theorem laurentMap_qExpand (f : R →+* S) (N : ℕ) [NeZero N] (x : LaurentSeries R) :
    laurentMap f (qExpand R N x) = qExpand S N (laurentMap f x) := by
  ext k
  rw [laurentMap_coeff]
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [qExpand_coeff_mul, qExpand_coeff_mul, laurentMap_coeff]
  · rw [qExpand_coeff_of_not_dvd N x hk, qExpand_coeff_of_not_dvd N _ hk, map_zero]

end LaurentMap

section FrobeniusExpansion

variable {R : Type*} [CommRing R] (p : ℕ) [NeZero p]

theorem qExpand_ofPowerSeries_eq_expand (u : PowerSeries R) :
    qExpand R p (HahnSeries.ofPowerSeries ℤ R u)
      = HahnSeries.ofPowerSeries ℤ R (PowerSeries.expand p (NeZero.ne p) u) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  ext k
  by_cases hpk : (p : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hpk
    rw [qExpand_coeff_mul]
    rcases lt_or_ge m 0 with hm | hm
    · have hpm : (p : ℤ) * m < 0 := mul_neg_of_pos_of_neg hp0 hm
      rw [ofPowerSeries_coeff_of_neg _ hm, ofPowerSeries_coeff_of_neg _ hpm]
    · lift m to ℕ using hm with m
      have hcast : ((p : ℤ) * (m : ℤ)) = ((p * m : ℕ) : ℤ) := by push_cast; ring
      rw [HahnSeries.ofPowerSeries_apply_coeff, hcast, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_expand_mul]
  · rw [qExpand_coeff_of_not_dvd p _ hpk]
    rcases lt_or_ge k 0 with hk | hk
    · exact (ofPowerSeries_coeff_of_neg _ hk).symm
    · lift k to ℕ using hk with k
      rw [HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_expand_of_not_dvd p (NeZero.ne p) u
          (fun ⟨m, hm⟩ => hpk ⟨m, by exact_mod_cast hm⟩)]

end FrobeniusExpansion

section KeyLemma

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem pow_char_single_one_eq (n : ℤ) :
    (HahnSeries.single n (1 : R)) ^ p
      = laurentMap (frobenius R p) (qExpand R p (HahnSeries.single n (1 : R))) := by
  haveI : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  rw [HahnSeries.single_pow, one_pow, qExpand_single, laurentMap_single,
    show frobenius R p 1 = 1 from (frobenius R p).map_one,
    show (p • n : ℤ) = (p : ℤ) * n from nsmul_eq_mul p n]

theorem pow_char_ofPowerSeries_eq (u : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R u) ^ p
      = laurentMap (frobenius R p)
          (qExpand R p (HahnSeries.ofPowerSeries ℤ R u)) := by
  haveI : ExpChar R p := ExpChar.prime (Fact.out : p.Prime)
  rw [qExpand_ofPowerSeries_eq_expand p u, laurentMap_ofPowerSeries, ← map_pow]
  congr 1
  exact (MvPowerSeries.map_frobenius_expand p (NeZero.ne p) (f := u)).symm

theorem pow_char_eq_laurentMap_frobenius_qExpand (s : LaurentSeries R) :
    s ^ p = laurentMap (frobenius R p) (qExpand R p s) := by
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart s]
  conv_rhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart s]
  rw [mul_pow, map_mul, map_mul, pow_char_single_one_eq p s.order]
  congr 1
  exact pow_char_ofPowerSeries_eq p s.powerSeriesPart

theorem pow_char_eq_qExpand_of_coeff_fixed (s : LaurentSeries R)
    (hfix : ∀ k : ℤ, (s.coeff k) ^ p = s.coeff k) :
    s ^ p = qExpand R p s := by
  rw [pow_char_eq_laurentMap_frobenius_qExpand p s]
  ext k
  rw [laurentMap_coeff, frobenius_def]
  by_cases hpk : (p : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hpk
    rw [qExpand_coeff_mul, hfix m]
  · rw [qExpand_coeff_of_not_dvd p _ hpk, zero_pow (Fact.out : p.Prime).ne_zero]

end KeyLemma

section IntCastImage

variable {K : Type*} [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]

theorem intCast_pow_char_eq (n : ℤ) : ((n : K) : K) ^ ℓ = (n : K) := by
  haveI : ExpChar K ℓ := ExpChar.prime (Fact.out : ℓ.Prime)
  have h : (frobenius K ℓ).comp (Int.castRingHom K) = Int.castRingHom K :=
    RingHom.ext_int _ _
  calc ((n : K) : K) ^ ℓ = frobenius K ℓ (Int.castRingHom K n) := rfl
    _ = ((frobenius K ℓ).comp (Int.castRingHom K)) n := rfl
    _ = Int.castRingHom K n := by rw [h]
    _ = (n : K) := rfl

theorem pow_char_laurentMap_intCast_eq_qExpand (sInt : LaurentSeries ℤ) :
    (laurentMap (Int.castRingHom K) sInt) ^ ℓ
      = qExpand K ℓ (laurentMap (Int.castRingHom K) sInt) :=
  pow_char_eq_qExpand_of_coeff_fixed ℓ (laurentMap (Int.castRingHom K) sInt)
    fun k => by rw [laurentMap_coeff]; exact intCast_pow_char_eq ℓ (sInt.coeff k)

end IntCastImage

end CharL
p2m_reactivate "FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand.ModularCurve.CharL"

end ModularCurve
p2m_reactivate "FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand.ModularCurve.CharL FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand.ModularCurve"

end
p2m_reactivate "FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand.ModularCurve.CharL FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand.ModularCurve"

open _root_.ModularCurve _root_.FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand.ModularCurve in
theorem solution {K : Type*} [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    (s : LaurentSeries ℤ) :
    (s.map (Int.castRingHom K)) ^ ℓ = qExpand K ℓ (s.map (Int.castRingHom K)) :=
  ModularCurve.CharL.pow_char_laurentMap_intCast_eq_qExpand ℓ s
end S_ModularCurve_map_intCast_pow_char_eq_qExpand
end FermatProofs
end
section

open ModularCurve
theorem ModularCurve.map_intCast_pow_char_eq_qExpand {K : Type*} [CommRing K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    (s : LaurentSeries ℤ) :
    (s.map (Int.castRingHom K)) ^ ℓ = qExpand K ℓ (s.map (Int.castRingHom K)) := by p2m_exact_reverting @_root_.FermatProofs.S_ModularCurve_map_intCast_pow_char_eq_qExpand.solution
end
section
namespace FermatProofs.S_ModularCurve_frobenius_identity_geom_unconditional

noncomputable section
open HahnSeries

namespace ModularCurve
p2m_export "ModularCurve" "jExpansionOverField jExpansionAtQPowOverField jExpansionOverField_eq_map_intCast qExpand qExpand_congr qExpand_qExpand jNum constantCoeff_jNum ofPowerSeries_coeff_of_neg jExpansion_pow map_intCast_pow_char_eq_qExpand"
p2m_open "ModularCurve"
namespace CharLRows

variable (K : Type*) [CommRing K]

theorem jExpansionOverField_pow (n : ℕ) :
    (jExpansionOverField K) ^ n = HahnSeries.single (-(n : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K ((jNum.map (Int.castRingHom K)) ^ n) := by
  have h : n • (-1 : ℤ) = -(n : ℤ) := by simp
  rw [jExpansionOverField, mul_pow, HahnSeries.single_pow, one_pow, h, ← map_pow]

theorem constantCoeff_jNum_map : PowerSeries.constantCoeff (jNum.map (Int.castRingHom K)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_jNum, map_one]

theorem coeff_jExpansionOverField_pow_self (n : ℕ) : ((jExpansionOverField K) ^ n).coeff (-(n : ℤ)) = 1 := by
  rw [jExpansionOverField_pow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, neg_add_cancel,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_jNum_map, one_pow]

theorem coeff_jExpansionOverField_pow_of_lt {n : ℕ} {m : ℤ} (hm : m < -(n : ℤ)) : ((jExpansionOverField K) ^ n).coeff m = 0 := by
  rw [jExpansionOverField_pow, HahnSeries.coeff_single_mul, one_mul]
  exact ofPowerSeries_coeff_of_neg _ (by omega)

theorem coeff_jExpansionOverField_neg_one : (jExpansionOverField K).coeff (-1 : ℤ) = 1 := by
  simpa using coeff_jExpansionOverField_pow_self K 1

theorem algebraMap_laurentSeries_eq_single (c : K) :
    algebraMap K (LaurentSeries K) c = HahnSeries.single 0 c := by
  have h1 : algebraMap K (PowerSeries K) c = PowerSeries.C c := by simp
  rw [HahnSeries.algebraMap_apply', h1, HahnSeries.ofPowerSeries_C]
  rfl

theorem aeval_jExpansionOverField_eq_zero {p : Polynomial K} (hp : Polynomial.aeval (jExpansionOverField K) p = 0) : p = 0 := by
  by_contra hp0
  set n := p.natDegree with hn
  have hcoeff : (Polynomial.aeval (jExpansionOverField K) p).coeff (-(n : ℤ)) = p.coeff n := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum,
      Finset.sum_eq_single n]
    · rw [algebraMap_laurentSeries_eq_single, HahnSeries.coeff_single_zero_mul,
        coeff_jExpansionOverField_pow_self, mul_one]
    · intro i hi hin
      have hilt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hin
      rw [algebraMap_laurentSeries_eq_single, HahnSeries.coeff_single_zero_mul,
        coeff_jExpansionOverField_pow_of_lt, mul_zero]
      omega
    · intro hn'
      exact absurd (Finset.self_mem_range_succ n) hn'
  rw [hp] at hcoeff
  simp only [HahnSeries.coeff_zero] at hcoeff
  exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hcoeff.symm)

theorem transcendental_jExpansionOverField : Transcendental K (jExpansionOverField K) :=
  transcendental_iff.mpr fun _ hp => aeval_jExpansionOverField_eq_zero K hp

theorem jExpansionOverField_ne_zero [Nontrivial K] : jExpansionOverField K ≠ 0 := by
  intro h
  have h1 : (jExpansionOverField K).coeff (-1 : ℤ) = 1 := coeff_jExpansionOverField_neg_one K
  rw [h, HahnSeries.coeff_zero] at h1
  exact zero_ne_one h1

theorem order_jExpansionOverField [Nontrivial K] : (jExpansionOverField K).order = -1 := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
  · rw [coeff_jExpansionOverField_neg_one]
    exact one_ne_zero
  · by_contra hlt
    rw [not_le] at hlt
    refine HahnSeries.coeff_order_eq_zero.not.mpr (jExpansionOverField_ne_zero K) ?_
    have h := coeff_jExpansionOverField_pow_of_lt K (n := 1) (m := (jExpansionOverField K).order)
      (by simpa using hlt)
    simpa using h

theorem qExpand_jExpansionOverField_eq_pow (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] :
    qExpand K ℓ (jExpansionOverField K) = (jExpansionOverField K) ^ ℓ := by
  rw [jExpansionOverField_eq_map_intCast K]
  exact (map_intCast_pow_char_eq_qExpand ℓ _).symm

theorem qExpand_jExpansionAtQPowOverField_eq_pow (N : ℕ) [NeZero N] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] :
    qExpand K ℓ (jExpansionAtQPowOverField K N) = (jExpansionAtQPowOverField K N) ^ ℓ := by
  rw [jExpansionAtQPowOverField, qExpand_qExpand, qExpand_congr (mul_comm ℓ N), ← qExpand_qExpand,
    qExpand_jExpansionOverField_eq_pow K ℓ, map_pow]

theorem frobenius_identity_geom (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] : jExpansionAtQPowOverField K ℓ = (jExpansionOverField K) ^ ℓ := by
  rw [jExpansionAtQPowOverField]; exact qExpand_jExpansionOverField_eq_pow K ℓ

end CharLRows

end ModularCurve
end

open _root_.ModularCurve _root_.FermatProofs.S_ModularCurve_frobenius_identity_geom_unconditional.ModularCurve in
theorem solution (K : Type*) [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ] :
    jExpansionAtQPowOverField K ℓ = (jExpansionOverField K) ^ ℓ :=
  CharLRows.frobenius_identity_geom K ℓ
end S_ModularCurve_frobenius_identity_geom_unconditional
end FermatProofs
end
section

open ModularCurve
theorem ModularCurve.frobenius_identity_geom_unconditional (K : Type*) [CommRing K] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ] :
    jExpansionAtQPowOverField K ℓ = (jExpansionOverField K) ^ ℓ := by p2m_exact_reverting @_root_.FermatProofs.S_ModularCurve_frobenius_identity_geom_unconditional.solution
end
