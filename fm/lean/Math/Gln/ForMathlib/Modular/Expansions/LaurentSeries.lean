import Gln.ForMathlib.LaurentSeries.Basic
import Gln.ForMathlib.LaurentSeries.Pole

open scoped LaurentSeries

namespace LaurentSeries

variable {R : Type*} [CommRing R] {φ : R⸨X⸩} {A : ℤ}

theorem exists_poleOrderLE_of_finite {ι : Type*} [Finite ι] (N : ℕ) [NeZero N] (φ : ι → R⸨X⸩) :
    ∃ a : ℕ, ∀ i, PoleOrderLE (a * N) (φ i) := by
  choose A hA using fun i => exists_poleOrderLE (φ i)
  obtain ⟨a, ha⟩ := Finite.exists_le A
  exact ⟨a, fun i => (hA i).mono (mod_cast (ha i).trans (Nat.le_mul_of_pos_right a (NeZero.pos N)))⟩

theorem PoleOrderLE.smul (hφ : PoleOrderLE A φ) (c : R) : PoleOrderLE A (c • φ) :=
  (hφ.startsWith.smul c).poleOrderLE

theorem PoleOrderLE.sum {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩}
    (hφ : ∀ i ∈ s, PoleOrderLE A (φ i)) : PoleOrderLE A (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) (.zero A) hφ

theorem PoleOrderLE.prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {A : ι → ℤ}
    (hφ : ∀ i ∈ s, PoleOrderLE (A i) (φ i)) : PoleOrderLE (∑ i ∈ s, A i) (∏ i ∈ s, φ i) :=
  (StartsWith.prod fun i hi => (hφ i hi).startsWith).poleOrderLE (by simp)

theorem hasSum_coeff_mul_ofPowerSeries [TopologicalSpace R] (φ : R⸨X⸩) (g : ℕ → R) (n : ℤ) :
    HasSum (fun m : ℕ => φ.coeff (n - m) * g m)
      ((φ * HahnSeries.ofPowerSeries ℤ R (.mk g)).coeff n) := by
  obtain ⟨A, hφ⟩ := exists_poleOrderLE φ
  have zero (m) (hm : m ∉ Finset.range (n + A + 1).toNat) : φ.coeff (n - m) * g m = 0 := by
    rw [hφ _ (by grind), zero_mul]
  rw [mul_comm φ, coeff_mul_eq_sum_Icc (poleOrderLE_coe _) hφ]
  simpa [Int.Icc_eq_finset_map, mul_comm] using hasSum_sum_of_ne_finset_zero zero

variable (e : ℕ) [NeZero e]

noncomputable def substXPow : R⸨X⸩ →+* R⸨X⸩ :=
  HahnSeries.embDomainRingHom (.mulLeft (e : ℤ)) (mul_right_injective₀ (NeZero.ne _))
    fun _ _ ↦ mul_le_mul_iff_right₀ (mod_cast NeZero.pos e)

theorem coeff_substXPow (f : R⸨X⸩) (n : ℤ) : (substXPow e f).coeff (e * n) = f.coeff n :=
  HahnSeries.embDomain_coeff

theorem coeff_substXPow_eq_ite (f : R⸨X⸩) (n : ℤ) :
    (substXPow e f).coeff n = if (e : ℤ) ∣ n then f.coeff (n / e) else 0 := by
  split_ifs with dvd
  · rw [← coeff_substXPow e f, Int.mul_ediv_cancel' dvd]
  · exact HahnSeries.embDomain_of_notMem_range fun ⟨m, eq⟩ ↦ dvd ⟨m, eq.symm⟩

theorem substXPow_coe (g : PowerSeries R) :
    substXPow e (g : R⸨X⸩) = g.expand e (NeZero.ne e) := by
  ext n
  obtain neg | nonneg := lt_or_ge n 0
  · simp [coeff_substXPow_eq_ite, PowerSeries.coeff_coe, neg,
      Int.ediv_neg_of_neg_of_pos neg (Nat.cast_pos.2 (NeZero.pos e))]
  · lift n to ℕ using nonneg
    simp only [coeff_substXPow_eq_ite, ← Int.natCast_ediv, Int.natCast_dvd_natCast,
      coeff_coe_powerSeries, PowerSeries.coeff_expand]

theorem StartsWith.substXPow {n : ℤ} {c : R} (hφ : StartsWith φ n c) :
    StartsWith (substXPow e φ) (e * n) c where
  eq_zero m hm := by
    have lt : m / e < n := Int.ediv_lt_of_lt_mul (mod_cast NeZero.pos e) (by rwa [mul_comm])
    simp [coeff_substXPow_eq_ite, hφ.eq_zero _ lt]
  coeff_eq := by rw [coeff_substXPow, hφ.coeff_eq]

theorem StartsWith.rescale {g : PowerSeries R} {n : ℕ} {c : R} (hg : StartsWith (g : R⸨X⸩) n c)
    (ζ : R) : StartsWith (g.rescale ζ : R⸨X⸩) n (ζ ^ n * c) where
  eq_zero m hm := by have := hg.eq_zero m hm; simp_all [PowerSeries.coeff_coe]
  coeff_eq := by simp [← hg.coeff_eq]

theorem coeff_pow_char {p : ℕ} (hp : p.Prime) [CharP R p] (φ : R⸨X⸩) (n : ℤ) :
    (φ ^ p).coeff n = if (p : ℤ) ∣ n then φ.coeff (n / p) ^ p else 0 := by
  have := Fact.mk hp
  have : CharP R⸨X⸩ p := charP_of_injective_ringHom HahnSeries.C_injective p
  have eq : frobenius R⸨X⸩ p = (mapRingHom (frobenius R p)).comp (substXPow p) :=
    ringHom_ext fun g ↦ by
      ext m
      simp [frobenius_def, ← map_pow, ← g.map_frobenius_expand p hp.ne_zero, substXPow_coe,
        PowerSeries.coeff_coe, PowerSeries.coeff_expand, hp.ne_zero]
  simpa [coeff_substXPow_eq_ite, frobenius_def, hp.ne_zero] using congr(($eq φ).coeff n)

end LaurentSeries

namespace Modular

open LaurentSeries

section Coefficients

variable {R : Type*} [CommRing R] {φ : R⸨X⸩}

noncomputable def eulerDerivative (φ : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single 1 1 * derivative R φ

@[simp] theorem coeff_eulerDerivative (φ : R⸨X⸩) (n : ℤ) :
    (eulerDerivative φ).coeff n = n * φ.coeff n := by
  simp [eulerDerivative, HahnSeries.coeff_single_mul]

def coeffSubring (S : Subring R) : Subring R⸨X⸩ where
  carrier := {φ | ∀ n, φ.coeff n ∈ S}
  mul_mem' {φ ψ} hφ hψ _ := HahnSeries.coeff_mul (x := φ) ▸ sum_mem fun _ _ => mul_mem (hφ _) (hψ _)
  one_mem' n := by simp [HahnSeries.coeff_one, ite_mem]
  add_mem' hφ hψ n := S.add_mem (hφ n) (hψ n)
  zero_mem' _ := S.zero_mem
  neg_mem' hφ n := S.neg_mem (hφ n)

theorem single_mem_coeffSubring {S : Subring R} (n : ℤ) {c : R} (hc : c ∈ S) :
    HahnSeries.single n c ∈ coeffSubring S :=
  fun m => by simp [HahnSeries.coeff_single, ite_mem, hc]

theorem ofPowerSeries_mem_coeffSubring {S : Subring R} {g : PowerSeries R}
    (hg : ∀ n, g.coeff n ∈ S) : HahnSeries.ofPowerSeries ℤ R g ∈ coeffSubring S :=
  fun n => by simp [PowerSeries.coeff_coe, ite_mem, hg]

theorem coeff_smul_mem {T : Type*} [SetLike T R] [AddSubgroupClass T R] {S : T}
    (hφ : φ ∈ coeffSubring ⊥) {c : R} (hc : c ∈ S) (n : ℤ) :
    (c • φ).coeff n ∈ S := by
  obtain ⟨k, hk⟩ := Subring.mem_bot.1 (hφ n)
  simpa [← hk, mul_comm c] using zsmul_mem hc k

theorem _root_.Subring.zpow_mem_of_inv_mem {K : Type*} [Field K] {S : Subring K}
    {x : K} (hx : x ∈ S)
    (inv_mem : x⁻¹ ∈ S) (k : ℤ) : x ^ k ∈ S := by
  obtain ⟨e, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using S.pow_mem hx e
  · simpa using S.pow_mem inv_mem e

theorem _root_.LaurentSeries.StartsWith.inv_mem_coeffSubring {K : Type*} [Field K] {S : Subring K}
    {φ : K⸨X⸩} {n : ℤ}
    {c : K} (start : StartsWith φ n c) (hφ : φ ∈ coeffSubring S) (ne : c ≠ 0 := by simp)
    (hc : c⁻¹ ∈ S := by simp) : φ⁻¹ ∈ coeffSubring S := by
  obtain ⟨g, rfl⟩ := exists_mapRingHom_eq S.subtype_injective fun n => ⟨⟨_, hφ n⟩, rfl⟩
  obtain rfl : g.coeff n = c := start.coeff_eq
  have unit : IsUnit (g.coeff n) := .of_mul_eq_one ⟨_, hc⟩ (Subtype.ext (mul_inv_cancel₀ ne))
  replace start : StartsWith g n (g.coeff n) := ⟨fun m hm => Subtype.ext (start.eq_zero m hm), rfl⟩
  obtain ⟨u, rfl⟩ : IsUnit g := by
    rwa [HahnSeries.isUnit_iff, HahnSeries.leadingCoeff_eq, start.order_eq unit.ne_zero]
  rw [← map_units_inv]
  exact fun n => (u⁻¹.val.coeff n).2

theorem substXPow_mem_coeffSubring {S : Subring R} (e : ℕ) [NeZero e] (hφ : φ ∈ coeffSubring S) :
    substXPow e φ ∈ coeffSubring S :=
  fun n => by simp [coeff_substXPow_eq_ite, ite_mem, hφ _]

theorem mapRingHom_eq_self_of_mem_coeffSubring_bot (hφ : φ ∈ coeffSubring ⊥) (σ : R →+* R) :
    LaurentSeries.mapRingHom σ φ = φ := by
  ext n
  obtain ⟨m, hm⟩ := Subring.mem_bot.1 (hφ n)
  simp [← hm]

end Coefficients

open ZMod (stdAddChar)

variable {N : ℕ} [NeZero N]

theorem stdAddChar_eq_pow (t : ZMod N) : stdAddChar t = stdAddChar (1 : ZMod N) ^ t.val := by
  simp [← AddChar.map_nsmul_eq_pow]

theorem stdAddChar_natCast_mul (a : ℕ) [NeZero a] (t : ℤ) :
    stdAddChar (a * t : ZMod (N * a)) = stdAddChar (t : ZMod N) := by
  simp only [← Int.cast_natCast (R := ZMod _) a, ← Int.cast_mul, ZMod.stdAddChar_coe]
  exact congrArg _ (by push_cast; field [NeZero.ne (a : ℂ)])

theorem eq_zero_of_eq_stdAddChar_mul {m : ℤ} (hm : ¬(N : ℤ) ∣ m) {z : ℂ}
    (eigen : z = stdAddChar (m : ZMod N) * z) : z = 0 := by
  refine eq_zero_of_mul_eq_self_left ?_ eigen.symm
  rwa [Ne, (ZMod.isPrimitive_stdAddChar N).zmod_char_eq_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

variable (N) in
theorem isPrimitiveRoot_stdAddChar : IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
  rw [← Int.cast_one, ZMod.stdAddChar_coe]
  simpa using Complex.isPrimitiveRoot_exp N (NeZero.ne N)

variable (N) in
noncomputable def cyclotomicExponent (σ : ℂ ≃+* ℂ) : ZMod N :=
  modularCyclotomicCharacter ℂ (Complex.card_rootsOfUnity N) σ

variable (N) in
theorem isUnit_cyclotomicExponent (σ : ℂ ≃+* ℂ) : IsUnit (cyclotomicExponent N σ) := Units.isUnit _

theorem map_stdAddChar (σ : ℂ ≃+* ℂ) (t : ZMod N) :
    σ (stdAddChar t) = stdAddChar (cyclotomicExponent N σ * t) := by
  have root : stdAddChar t ^ N = 1 := by simp [← AddChar.map_nsmul_eq_pow]
  simpa [← AddChar.map_nsmul_eq_pow] using! modularCyclotomicCharacter.spec ℂ
    (Complex.card_rootsOfUnity N) σ (rootsOfUnity.mkOfPowEq _ root).2

theorem cyclotomicExponent_eq {σ : ℂ ≃+* ℂ} {l : ℕ}
    (hσ : σ (stdAddChar (1 : ZMod N)) = stdAddChar (1 : ZMod N) ^ l) : cyclotomicExponent N σ = l :=
  ZMod.injective_stdAddChar (by simpa [map_stdAddChar, ← AddChar.map_nsmul_eq_pow] using hσ)

variable (N) in
noncomputable def cyclotomicIntegers : Subring ℂ := .closure {stdAddChar (1 : ZMod N)}

theorem stdAddChar_mem_cyclotomicIntegers (t : ZMod N) : stdAddChar t ∈ cyclotomicIntegers N :=
  stdAddChar_eq_pow t ▸ pow_mem (Subring.subset_closure (Set.mem_singleton _)) t.val

theorem cyclotomicIntegers_le (O : ValuationSubring ℂ) : cyclotomicIntegers N ≤ O.toSubring := by
  have pow_eq_one : O.valuation (stdAddChar (1 : ZMod N)) ^ N = 1 := by
    simp [← map_pow, ← AddChar.map_nsmul_eq_pow]
  exact Subring.closure_le.2 <| Set.singleton_subset_iff.2 <|
    O.mem_of_valuation_le_one _ ((pow_le_one_iff (NeZero.ne N)).1 pow_eq_one.le)

end Modular
