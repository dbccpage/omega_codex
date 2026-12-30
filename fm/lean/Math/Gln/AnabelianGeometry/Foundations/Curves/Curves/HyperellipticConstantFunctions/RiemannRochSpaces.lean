import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem uniformizer_valuation_pos₃ (V : B.HPlace K F) {t : F} (ht : B.IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

theorem inL_sub₃ {D : B.HDiv K F} {a b : F} (ha : B.InL D a) (hb : B.InL D b) :
    B.InL D (a - b) := fun V t ht =>
  le_trans (V.1.valuation.map_sub a b) (max_le (ha V t ht) (hb V t ht))

theorem inL_mono₅ {D D' : B.HDiv K F} (hle : D ≤ D') {h : F} (hh : B.InL D h) : B.InL D' h :=
  fun V t ht => le_trans (hh V t ht)
    (zpow_le_zpow_right_of_le_one₀ (uniformizer_valuation_pos₃ V ht) ht.1.le (neg_le_neg (hle V)))

theorem inL_zero_of_disjoint_support {D D' : B.HDiv K F} (hDD : ∀ V, D V = 0 ∨ D' V = 0) {h : F}
    (hh : B.InL D h) (hh' : B.InL D' h) : B.InL (0 : B.HDiv K F) h := by
  intro V t ht
  rcases hDD V with e | e
  · have := hh V t ht; rwa [e] at this
  · have := hh' V t ht; rwa [e] at this

theorem neg_le_ord_of_inL {E Dh : B.HDiv K F} {h : F} (hD : B.IsDivOf K F h Dh) (hL : B.InL E h)
    (V : B.HPlace K F) {t : F} (ht : B.IsUnif V t) : -E V ≤ Dh V := by
  have h1 := hL V t ht
  rw [hD V t ht] at h1
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (uniformizer_valuation_pos₃ V ht) ht.1).1 h1

theorem one_le_ord_of_valuation_lt_one {Dh : B.HDiv K F} {h : F} (hD : B.IsDivOf K F h Dh)
    (V : B.HPlace K F) {t : F} (ht : B.IsUnif V t) (hz : V.1.valuation h < 1) : 1 ≤ Dh V := by
  have h1 := ht.2 h hz
  rw [hD V t ht] at h1
  have h2 : V.1.valuation t ^ Dh V ≤ V.1.valuation t ^ (1 : ℤ) := by rw [zpow_one]; exact h1
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (uniformizer_valuation_pos₃ V ht) ht.1).1 h2

end K
end PadicSections

end
