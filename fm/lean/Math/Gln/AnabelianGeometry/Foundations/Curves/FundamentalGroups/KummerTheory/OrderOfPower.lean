import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace K
namespace OrderOfKummerPower

variable {Om F M : Type} [Field Om] [Field F] [Field M] [Algebra Om F] [Algebra F M]

theorem val_eq_iff (V : B.HPlace Om F) (W : ValuationSubring M)
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V.1) (a b : F) :
    W.valuation (algebraMap F M a) = W.valuation (algebraMap F M b) ↔
      V.1.valuation a = V.1.valuation b := by
  have e : (W.valuation.comap (algebraMap F M)).IsEquiv V.1.valuation := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.valuation_le_one_iff]
    exact hW x
  have := e.eq_iff (r := a) (s := b)
  simpa using this

theorem dvd_ord (n : ℕ) (hn : n ≠ 0) (h : F) (w : M) (hwn : w ^ n = algebraMap F M h) (hh : h ≠ 0)
    (V : B.HPlace Om F) (W : ValuationSubring M) (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V.1)
    (hram : ∀ a : M, ∃ b : F, W.valuation a = W.valuation (algebraMap F M b))
    (hdivb : ∀ b : F, b ≠ 0 → ∃ Db : B.HDiv Om F, B.IsDivOf Om F b Db)
    (D0 : B.HDiv Om F) (hD0 : B.IsDivOf Om F h D0) (t : F) (ht : B.IsUnif V t) :
    (n : ℤ) ∣ D0 V := by
  obtain ⟨b, hb⟩ := hram w
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hn, eq_comm, map_eq_zero] at hwn
    exact hh hwn
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hb
    exact hw0 hb
  have h1 : W.valuation (algebraMap F M h) = W.valuation (algebraMap F M (b ^ n)) := by
    rw [← hwn, map_pow, map_pow, map_pow, hb]
  rw [val_eq_iff V W hW, map_pow] at h1
  obtain ⟨Db, hDb⟩ := hdivb b hb0
  rw [hD0 V t ht, hDb V t ht, ← zpow_natCast, ← zpow_mul] at h1
  have ht0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have ht1 : V.1.valuation t ≠ 1 := ne_of_lt ht.1
  rw [zpow_right_inj₀ (zero_lt_iff.2 ht0) ht1] at h1
  exact ⟨Db V, by rw [h1, mul_comm]⟩

theorem div_of_dvd (n : ℕ) (h : F) (D0 : B.HDiv Om F) (hD0 : B.IsDivOf Om F h D0)
    (hd : ∀ (V : B.HPlace Om F) (t : F), B.IsUnif V t → (n : ℤ) ∣ D0 V) :
    ∃ D : B.HDiv Om F, B.IsDivOf Om F h (n • D) := by
  refine ⟨Finsupp.mapRange (fun z : ℤ => z / (n : ℤ)) (by simp) D0, fun V t ht => ?_⟩
  rw [hD0 V t ht, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul,
    Int.mul_ediv_cancel' (hd V t ht)]

end OrderOfKummerPower
end K
end PadicSections

end
