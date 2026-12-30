import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.TorsionCount
import Gln.AnabelianGeometry.Foundations.Curves.PicardGroup.SaturationIndex
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace ValueGroupZpowInjective

private theorem units_zpow_inj_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (u : Γˣ) (h1 : u < 1) {n m : ℤ} (h : u ^ n = u ^ m) : n = m := by
  have key : ∀ j : ℕ, u ^ (j + 1) < 1 := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih => rw [pow_succ]; exact mul_lt_one' ih h1
  have side : ∀ a b : ℤ, a < b → u ^ a ≠ u ^ b := by
    intro a b hab hh
    have hk0 : ((b - a - 1).toNat : ℤ) = b - a - 1 := Int.toNat_of_nonneg (by omega)
    set k := (b - a - 1).toNat
    have hk : b = a + k + 1 := by omega
    have : u ^ b = u ^ a * u ^ (k + 1) := by
      rw [hk, add_assoc, zpow_add]; norm_cast
    rw [this, eq_comm, mul_eq_left] at hh
    exact (key k).ne hh
  rcases lt_trichotomy n m with hl | he | hg
  · exact absurd h (side _ _ hl)
  · exact he
  · exact absurd h.symm (side _ _ hg)


theorem zpow_inj_of_ne_zero_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : γ ≠ 0)
    (h1 : γ < 1) {n m : ℤ} (h : γ ^ n = γ ^ m) : n = m := by
  apply units_zpow_inj_of_lt_one (Units.mk0 γ h0) (by rw [← Units.val_lt_val]; simpa using h1)
  ext; simpa [Units.val_zpow_eq_zpow_val] using h

end ValueGroupZpowInjective

namespace SUnitExceptionalSet
open KummerReductionSourceData ValueGroupZpowInjective

theorem sUnitPowerIsConstantMulPower_holds : PicardSUnitPowerIsConstantMulPower := by
  classical
  intro k K _ _ _ _ hF S hSf hS
  have hPl : ∀ v : S, (∀ c : k, algebraMap k K c ∈ v.1) ∧ v.1 ≠ ⊤ :=
    fun v => ⟨(hS v.2).2, (hS v.2).1⟩
  let P : S → B.HPlace k K := fun v => ⟨v.1, hPl v⟩
  have hdata := fun v : S => (PadicSections.H.placesDiscreteFiniteDegree_holds k K hF (P v)).1
  choose t ht hdisc using hdata
  have hγ0 : ∀ v : S, v.1.valuation (t v) ≠ 0 := fun v => PadicSections.B.Voc_unif_ne_zero (P v) (ht v)
  have hγ1 : ∀ v : S, v.1.valuation (t v) < 1 := fun v => (ht v).1
  let ord : S → K → ℤ := fun v a => if h : a = 0 then 0 else Classical.choose (hdisc v a h)
  have hord : ∀ v a, a ≠ 0 → v.1.valuation a = v.1.valuation (t v) ^ ord v a := by
    intro v a ha
    simp only [ord, dif_neg ha]
    exact Classical.choose_spec (hdisc v a ha)
  have hmul : ∀ v a b, a ≠ 0 → b ≠ 0 → ord v (a * b) = ord v a + ord v b := by
    intro v a b ha hb
    apply zpow_inj_of_ne_zero_of_lt_one (hγ0 v) (hγ1 v)
    rw [← hord v _ (mul_ne_zero ha hb), zpow_add₀ (hγ0 v), ← hord v a ha, ← hord v b hb, map_mul]
  have hone : ∀ v, ord v 1 = 0 := by
    intro v
    apply zpow_inj_of_ne_zero_of_lt_one (hγ0 v) (hγ1 v)
    rw [← hord v 1 one_ne_zero, map_one, zpow_zero]
  let SU : Set K := {u | u ≠ 0 ∧ ∀ w ∈ PlacesOverSubfield (K := K) k, w ∉ S → w.valuation u = 1}
  let L : AddSubgroup (S → ℤ) :=
    { carrier := {x | ∃ u ∈ SU, ∀ v, ord v u = x v}
      zero_mem' := ⟨1, ⟨one_ne_zero, fun w _ _ => map_one _⟩, fun v => hone v⟩
      add_mem' := by
        rintro x y ⟨a, ⟨ha0, ha⟩, hax⟩ ⟨b, ⟨hb0, hb⟩, hby⟩
        refine ⟨a * b, ⟨mul_ne_zero ha0 hb0, fun w hw hwS => by
          rw [map_mul, ha w hw hwS, hb w hw hwS, one_mul]⟩, fun v => ?_⟩
        rw [hmul v a b ha0 hb0, hax, hby]; rfl
      neg_mem' := by
        rintro x ⟨a, ⟨ha0, ha⟩, hax⟩
        refine ⟨a⁻¹, ⟨inv_ne_zero ha0, fun w hw hwS => by
          rw [map_inv₀, ha w hw hwS, inv_one]⟩, fun v => ?_⟩
        have := hmul v a a⁻¹ ha0 (inv_ne_zero ha0)
        rw [mul_inv_cancel₀ ha0, hone, hax] at this
        show ord v a⁻¹ = -x v
        omega }
  have : Finite S := hSf.to_subtype
  obtain ⟨h, hh1, hsat⟩ := SublatticeSaturation.exists_exponent_smul_mem_of_saturation L
  refine ⟨h, hh1, ?_⟩
  intro N hN b hb0 hbout hbS
  have hy := fun v : S => hbS v.1 v.2
  choose y hy using hy
  have hy0 : ∀ v : S, y v ≠ 0 := by
    intro v h0
    have := hy v
    rw [h0, map_zero, zero_pow (by omega)] at this
    exact hb0 ((Valuation.zero_iff _).1 this)
  let D : S → ℤ := fun v => ord v (y v)
  have hbord : ∀ v, ord v b = N * D v := by
    intro v
    apply zpow_inj_of_ne_zero_of_lt_one (hγ0 v) (hγ1 v)
    rw [← hord v b hb0, hy v, hord v (y v) (hy0 v), ← zpow_natCast, ← zpow_mul, mul_comm]
  have hND : N • D ∈ L := ⟨b, ⟨hb0, hbout⟩, fun v => by rw [hbord]; simp [D]⟩
  obtain ⟨u, ⟨hu0, hu⟩, hux⟩ := hsat N D hN hND
  set c := b ^ h / u ^ N with hc
  have huN : u ^ N ≠ 0 := pow_ne_zero _ hu0
  have hc1 : ∀ w ∈ PlacesOverSubfield (K := K) k, w.valuation c = 1 := by
    intro w hw
    have hne : w.valuation (u ^ N) ≠ 0 := by rwa [Ne, Valuation.zero_iff]
    rw [hc, map_div₀, div_eq_one_iff_eq hne]
    by_cases hwS : w ∈ S
    · let v : S := ⟨w, hwS⟩
      have hu' : ord v u = h * D v := by rw [hux v]; simp
      show v.1.valuation (b ^ h) = v.1.valuation (u ^ N)
      rw [map_pow, map_pow, hord v b hb0, hord v u hu0, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, hbord, hu']
      congr 1; ring
    · rw [map_pow, map_pow, hbout w hw hwS, hu w hw hwS, one_pow, one_pow]
  have halg : IsAlgebraic k c := by
    by_contra hna
    obtain ⟨Q, hQ⟩ := PadicSections.Y.exists_zero_of_transcendental₂ (K := k) hna
    have := hc1 Q.1 ⟨Q.2.2, Q.2.1⟩
    rw [this] at hQ
    exact lt_irrefl _ hQ
  obtain ⟨κ, hκ⟩ := hF.2.2 c halg
  refine ⟨u, κ, ?_⟩
  rw [hκ, hc, div_mul_cancel₀ _ huN]

end SUnitExceptionalSet
end G
end PadicSections
