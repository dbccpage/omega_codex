import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.Compatibility.Lemmas
later_mathlib

open HahnSeries (single)
open scoped LaurentSeries PowerSeries

noncomputable section

namespace LaurentSeries

variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]

theorem algebraMap_eq_hahnSeriesC (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.C a := by
  simp [HahnSeries.algebraMap_apply']

theorem smul_eq_algebraMap_mul (a : R) (f : R⸨X⸩) : a • f = algebraMap R R⸨X⸩ a * f := by
  rw [algebraMap_eq_hahnSeriesC, HahnSeries.C_mul_eq_smul]

instance isScalarTower_algebra_self :
    @IsScalarTower R R⸨X⸩ R⸨X⸩ Algebra.toSMul _ HahnSeries.instSMul :=
  @IsScalarTower.mk R R⸨X⸩ R⸨X⸩ Algebra.toSMul _ HahnSeries.instSMul fun a f g ↦ by
    rw [smul_eq_algebraMap_mul a, smul_eq_mul, smul_eq_mul, Algebra.smul_def, mul_assoc]

instance isScalarTower_algebra_of_tower {T : Type*} [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : @IsScalarTower R S T⸨X⸩ _ Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by
    simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      IsScalarTower.algebraMap_apply R S T]

theorem isUnit_single_one (m : ℤ) : IsUnit (single m 1 : R⸨X⸩) :=
  .of_mul_eq_one (single (-m) 1) (by simp [HahnSeries.single_mul_single])

theorem coeff_mul_eq_sum_Icc {f g : R⸨X⸩} {a b : ℤ}
    (hf : ∀ k < a, f.coeff k = 0) (hg : ∀ k < b, g.coeff k = 0) (m : ℤ) :
    (f * g).coeff m = ∑ k ∈ Finset.Icc a (m - b), f.coeff k * g.coeff (m - k) := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.1) ?mem_Icc ?injective
    (fun k _ hk ↦ ⟨(k, m - k), ?onto, hk, rfl⟩) ?same_term
  all_goals simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, Finset.mem_Icc]
  case mem_Icc | injective | same_term => grind
  case onto => exact ⟨left_ne_zero_of_mul hk, right_ne_zero_of_mul hk, add_sub_cancel k m⟩

theorem exists_eq_single_mul_coe {f : R⸨X⸩} {m : ℤ} (hf : ∀ n < m, f.coeff n = 0) :
    ∃ g : R⟦X⟧, f = single m 1 * (g : R⸨X⸩) := by
  refine ⟨.mk fun n ↦ f.coeff (n + m), HahnSeries.ext (funext fun n ↦ ?_)⟩
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hn
  · exact hf n (by omega)
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn), sub_add_cancel]

theorem order_eq_of_coeff {f : R⸨X⸩} {m : ℤ} (hf : ∀ n < m, f.coeff n = 0) (hm : f.coeff m ≠ 0) :
    f.order = m :=
  (HahnSeries.order_le_of_coeff_ne_zero hm).antisymm <|
    (HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hm)).2 hf

theorem valuation_eq_exp_neg_order {f : F⸨X⸩} (hf : f ≠ 0) :
    Valued.v f = WithZero.exp (-f.order) := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ, Valued.v f = WithZero.exp (-D) :=
    ⟨-WithZero.log (Valued.v f), by simp [WithZero.exp_log, hf]⟩
  have order_eq : f.order = D := eq_of_forall_le_iff fun m ↦ by
    simp [HahnSeries.le_order_iff_forall hf, ← valuation_le_iff_coeff_lt_eq_zero, hD]
  rw [hD, order_eq]

theorem ringHom_ext {σ τ : R⸨X⸩ →+* S} (h : ∀ g : R⟦X⟧, σ g = τ g) : σ = τ :=
  IsLocalization.ringHom_ext (.powers (PowerSeries.X : R⟦X⟧)) (RingHom.ext h)

def mapRingHom (e : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map e
  map_one' := HahnSeries.map_one e.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul e.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero e.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add e.toAddMonoidHom

@[simp]
theorem coeff_mapRingHom (e : R →+* S) (f : R⸨X⸩) (n : ℤ) :
    (mapRingHom e f).coeff n = e (f.coeff n) := rfl

@[simp]
theorem mapRingHom_id (f : R⸨X⸩) : mapRingHom (RingHom.id R) f = f := rfl

@[simp]
theorem mapRingHom_single (e : R →+* S) (n : ℤ) (a : R) :
    mapRingHom e (single n a) = single n (e a) := by
  ext m
  simp [HahnSeries.coeff_single, apply_ite e]

theorem mapRingHom_algebraMap (e : R →+* S) (a : R) :
    mapRingHom e (algebraMap R R⸨X⸩ a) = algebraMap S S⸨X⸩ (e a) := by
  rw [algebraMap_eq_hahnSeriesC, algebraMap_eq_hahnSeriesC]
  exact HahnSeries.map_C a e

theorem mapRingHom_injective {e : R →+* S} (he : Function.Injective e) :
    Function.Injective (mapRingHom e) :=
  fun _ _ eq ↦ HahnSeries.ext (funext fun n ↦ he congr(($eq).coeff n))

theorem order_mapRingHom {e : R →+* S} (he : Function.Injective e) (f : R⸨X⸩) :
    (mapRingHom e f).order = f.order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  refine order_eq_of_coeff (fun n hn ↦ ?_) ?_
  · simp [HahnSeries.coeff_eq_zero_of_lt_order hn]
  · simpa [map_eq_zero_iff e he] using hf

def twist (σ : R →+* S) (μ : Sˣ) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := ⟨fun n : ℤ ↦ ↑(μ ^ n) * σ (f.coeff n),
    f.isPWO_support.mono fun n ↦ mt (by simp +contextual)⟩
  map_one' := by
    ext
    simp +contextual [HahnSeries.coeff_one, apply_ite σ]
  map_mul' f g := by
    ext n
    have below (h : R⸨X⸩) (k) : k < h.order → h.coeff k = 0 := HahnSeries.coeff_eq_zero_of_lt_order
    rw [coeff_mul_eq_sum_Icc (a := f.order) (b := g.order)
      (by simp +contextual [below]) (by simp +contextual [below])]
    simp only [coeff_mul_eq_sum_Icc (below f) (below g), map_sum, map_mul, Finset.mul_sum,
      mul_mul_mul_comm _ (σ _),
      ← Units.val_mul, ← zpow_add, add_sub_cancel]
  map_zero' := by
    ext
    simp
  map_add' f g := by
    ext
    simp [mul_add]

@[simp]
theorem coeff_twist (σ : R →+* S) (μ : Sˣ) (f : R⸨X⸩) (n : ℤ) :
    (twist σ μ f).coeff n = ↑(μ ^ n) * σ (f.coeff n) := rfl

@[simp]
theorem twist_single (σ : R →+* S) (μ : Sˣ) (n : ℤ) (c : R) :
    twist σ μ (single n c) = single n (↑(μ ^ n) * σ c) := by
  ext
  simp +contextual [HahnSeries.coeff_single, apply_ite σ]

abbrev rescale (μ : Rˣ) : R⸨X⸩ →+* R⸨X⸩ := twist (.id R) μ

theorem exists_mapRingHom_eq {e : R →+* S} (he : Function.Injective e) {f : S⸨X⸩}
    (coeff_mem : ∀ n, f.coeff n ∈ e.range) : ∃ g : R⸨X⸩, mapRingHom e g = f := by
  choose c hc using coeff_mem
  have support_le : Function.support c ⊆ f.support := fun n hn ↦ by
    simpa [← hc, map_eq_zero_iff e he] using hn
  exact ⟨⟨c, f.isPWO_support.mono support_le⟩, HahnSeries.ext (funext hc)⟩

theorem exists_mapRingHom_subtype_eq {O : ValuationSubring F} {f : F⸨X⸩} (hf : ∀ n, f.coeff n ∈ O) :
    ∃ g : O⸨X⸩, mapRingHom O.subtype g = f :=
  exists_mapRingHom_eq O.subtype_injective fun n ↦ ⟨⟨_, hf n⟩, rfl⟩

theorem derivative_mapRingHom (e : R →+* S) (f : R⸨X⸩) :
    derivative S (mapRingHom e f) = mapRingHom e (derivative R f) := by
  ext n
  simp

theorem derivative_coe (g : PowerSeries R) :
    derivative R (g : R⸨X⸩) = (CompatibilityTheory.PowerSeries.derivative R g : PowerSeries R) := by
  ext n
  obtain neg | nonneg := lt_or_ge n 0
  · obtain rfl | lt : n = -1 ∨ n + 1 < 0 := by omega
    all_goals simp [PowerSeries.coeff_coe, *]
  · lift n to ℕ using nonneg
    rw [derivative_apply, hasseDeriv_coeff, ← Nat.cast_add, coeff_coe_powerSeries,
      coeff_coe_powerSeries]
    simp [PowerSeries.coeff_derivative, mul_comm]

open Finset in
theorem hasseDeriv_mul (n : ℕ) (f g : R⸨X⸩) :
    hasseDeriv R n (f * g) = ∑ p ∈ antidiagonal n, hasseDeriv R p.1 f * hasseDeriv R p.2 g := by
  ext l
  have below (h : R⸨X⸩) : ∀ k < h.order, h.coeff k = 0 :=
    fun _ ↦ HahnSeries.coeff_eq_zero_of_lt_order
  have below_deriv (h : R⸨X⸩) (i : ℕ) : ∀ k < h.order - i, (hasseDeriv R i h).coeff k = 0 :=
    fun k hk ↦ by simp [below h (k + i) (by omega)]
  have coeff_term (p) (hp : p ∈ antidiagonal n) :
      (hasseDeriv R p.1 f * hasseDeriv R p.2 g).coeff l = ∑ k ∈ Icc f.order (l + n - g.order),
        (Ring.choose k p.1 * Ring.choose (l + n - k) p.2) • (f.coeff k * g.coeff (l + n - k)) := by
    obtain rfl := mem_antidiagonal.1 hp
    rw [coeff_mul_eq_sum_Icc (below_deriv f p.1) (below_deriv g p.2)]
    refine sum_equiv (.addRight (p.1 : ℤ)) (by simp; omega) fun k _ ↦ ?_
    simp [smul_smul, mul_comm, add_sub_add_comm, sub_add_eq_add_sub, -zsmul_eq_mul]
  rw [HahnSeries.coeff_sum, sum_congr rfl coeff_term, sum_comm, hasseDeriv_coeff,
    coeff_mul_eq_sum_Icc (below f) (below g), smul_sum]
  simp only [← sum_smul, ← Ring.add_choose_eq n (Commute.all (_ : ℤ) _), add_sub_cancel]

theorem derivative_mul (f g : R⸨X⸩) :
    derivative R (f * g) = f * derivative R g + g * derivative R f := by
  simpa [Finset.Nat.antidiagonal_succ, mul_comm g] using hasseDeriv_mul 1 f g

def derivation : Derivation R R⸨X⸩ R⸨X⸩ where
  toFun f := derivative R f
  map_add' := map_add _
  map_smul' a f := by
    rw [Algebra.smul_def, algebraMap_eq_hahnSeriesC, HahnSeries.C_mul_eq_smul, map_smul]
    rfl
  map_one_eq_zero' := by
    simp [← HahnSeries.single_zero_one]
  leibniz' := derivative_mul

@[simp]
theorem derivation_apply (f : R⸨X⸩) : derivation f = derivative R f := rfl

end LaurentSeries
