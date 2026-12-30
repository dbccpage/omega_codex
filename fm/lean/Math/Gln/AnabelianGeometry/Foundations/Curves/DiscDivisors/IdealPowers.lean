import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularityCriterion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def MemPlaceIdealPow (V : HPlace k F) (π : F) (N : ℤ) (x : F) : Prop := V.1.valuation x ≤ V.1.valuation π ^ N

theorem memPlaceIdealPow_add {V : HPlace k F} {π : F} {N : ℤ} {x y : F} (hx : MemPlaceIdealPow V π N x) (hy : MemPlaceIdealPow V π N y) :
    MemPlaceIdealPow V π N (x + y) := le_trans (Valuation.map_add _ _ _) (max_le hx hy)

theorem memPlaceIdealPow_neg {V : HPlace k F} {π : F} {N : ℤ} {x : F} (hx : MemPlaceIdealPow V π N x) : MemPlaceIdealPow V π N (-x) := by
  unfold MemPlaceIdealPow; rwa [Valuation.map_neg]

theorem memPlaceIdealPow_sub {V : HPlace k F} {π : F} {N : ℤ} {x y : F} (hx : MemPlaceIdealPow V π N x) (hy : MemPlaceIdealPow V π N y) :
    MemPlaceIdealPow V π N (x - y) := by rw [sub_eq_add_neg]; exact memPlaceIdealPow_add hx (memPlaceIdealPow_neg hy)

theorem memPlaceIdealPow_mul {V : HPlace k F} {π : F} (hπ : IsUnif V π) {N N' : ℤ} {x y : F} (hx : MemPlaceIdealPow V π N x) (hy : MemPlaceIdealPow V π N' y) :
    MemPlaceIdealPow V π (N + N') (x * y) := by
  unfold MemPlaceIdealPow at *
  rw [map_mul, zpow_add₀ (ne_of_gt (isUnif_valuation_pos V hπ))]
  exact mul_le_mul' hx hy

theorem memPlaceIdealPow_mono {V : HPlace k F} {π : F} (hπ : IsUnif V π) {N N' : ℤ} (h : N' ≤ N) {x : F} (hx : MemPlaceIdealPow V π N x) :
    MemPlaceIdealPow V π N' x :=
  le_trans hx (zpow_le_zpow_right_of_le_one₀ (isUnif_valuation_pos V hπ) hπ.1.le h)

theorem memPlaceIdealPow_zero_iff (V : HPlace k F) (π : F) (x : F) : MemPlaceIdealPow V π 0 x ↔ x ∈ V.1 := by
  unfold MemPlaceIdealPow; rw [zpow_zero, V.1.valuation_le_one_iff]

theorem memPlaceIdealPow_iff_le_divisor {V : HPlace k F} {π : F} (hπ : IsUnif V π) {x : F} {E : HDiv k F} (hE : IsDivOf k F x E) (N : ℤ) :
    MemPlaceIdealPow V π N x ↔ N ≤ E V := by
  unfold MemPlaceIdealPow; rw [hE V π hπ]
  exact zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos V hπ) hπ.1

theorem memPlaceIdealPow_one_sub_value {V : HPlace k F} {π : F} (hπ : IsUnif V π) {x : F} {c : k} (h : Val V x c) :
    MemPlaceIdealPow V π 1 (x - algebraMap k F c) := by
  unfold MemPlaceIdealPow; rw [zpow_one]; exact hπ.2 _ h

theorem memPlaceIdealPow_pow {V : HPlace k F} {π : F} (hπ : IsUnif V π) {x : F} (hx : MemPlaceIdealPow V π 1 x) (n : ℕ) :
    MemPlaceIdealPow V π n (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact (memPlaceIdealPow_zero_iff V π 1).2 V.1.one_mem
  | succ n ih => rw [pow_succ]; have := memPlaceIdealPow_mul hπ ih hx; push_cast; exact this

end PadicSections.G.LocalCurveModels.Q.DeL
