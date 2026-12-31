import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.ShiftedSeriesProduct
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section DiscFactorisationAssembly
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

def HasShiftedCoefficients (x : K) (j : Fin (r + 1)) (m : ℕ) (φ : PowerSeries S) : Prop :=
  ∀ n : ℤ, C.co x j n = if n + (m : ℤ) < 0 then 0 else PowerSeries.coeff (n + (m : ℤ)).toNat φ

variable {C}

theorem hasShiftedCoefficients_mul {x y : K} {j : Fin (r + 1)} {m m' : ℕ} {φ φ' : PowerSeries S}
    (hx : HasShiftedCoefficients C x j m φ) (hy : HasShiftedCoefficients C y j m' φ') : HasShiftedCoefficients C (x * y) j (m + m') (φ * φ') := by
  intro n
  have h := C.mu x y j n
  have e : (fun i => C.co x j i * C.co y j (n - i)) = fun i =>
      (if i + (m : ℤ) < 0 then 0 else PowerSeries.coeff (i + m).toNat φ) *
      (if n - i + (m' : ℤ) < 0 then 0 else PowerSeries.coeff (n - i + m').toNat φ') := funext fun i => by rw [hx i, hy (n - i)]
  rw [e] at h
  exact h.unique (hasSum_shifted_coeff_mul φ φ' m m' n)

theorem hasShiftedCoefficients_one (j : Fin (r + 1)) : HasShiftedCoefficients C 1 j 0 1 := by
  intro n
  rw [show (1 : K) = C.c 1 from (map_one _).symm, C.cs, PowerSeries.coeff_one]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [if_neg (by omega), if_pos (by omega)]
  · subst hn; simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem hasShiftedCoefficients_pow {x : K} {j : Fin (r + 1)} {m : ℕ} {φ : PowerSeries S} (hx : HasShiftedCoefficients C x j m φ) (e : ℕ) :
    HasShiftedCoefficients C (x ^ e) j (e * m) (φ ^ e) := by
  induction e with
  | zero => simpa using hasShiftedCoefficients_one j
  | succ e ih => rw [pow_succ, pow_succ, add_mul, one_mul]; exact hasShiftedCoefficients_mul ih hx

theorem coeff_of_eq_of_polarOrder_le_one (g : LaurentCoefficientFamily r S) (hb : ∃ M : ℝ, ∀ j i, ‖g j i‖ ≤ M) (ht : ∀ j, ∀ i < (-1 : ℤ), g j i = 0) :
    C.co (C.toLr.of g) = g := by
  have hex : ∃ x, C.co x = g := by
    refine (C.rg g).2 ⟨hb, fun j => ?_⟩
    refine (tendsto_const_nhds (x := (0 : S))).congr' ?_
    filter_upwards [eventually_lt_atBot (-1 : ℤ)] with i hi
    exact (ht j i hi).symm
  exact Classical.epsilon_spec hex

theorem hasShiftedCoefficients_pt (j j' : Fin (r + 1)) (z : S) :
    (j' = j → HasShiftedCoefficients C (C.pt j' z) j 1 (PowerSeries.X - algebraMap S (PowerSeries S) z)) ∧
    (j' ≠ j → HasShiftedCoefficients C (C.pt j' z) j 0 1) := by
  set g : LaurentCoefficientFamily r S := Pi.single j' (Pi.single (-1) z) with hg
  have hco : C.co (C.toLr.of g) = g := coeff_of_eq_of_polarOrder_le_one g ⟨‖z‖, fun a i => by
    by_cases ha : a = j'
    · subst ha; by_cases hi : i = -1
      · subst hi; simp [g]
      · simp [g, Pi.single_eq_of_ne hi]
    · simp [g, Pi.single_eq_of_ne ha]⟩ fun a i hi => by
    by_cases ha : a = j'
    · subst ha; simp [g, Pi.single_eq_of_ne hi.ne]
    · simp [g, Pi.single_eq_of_ne ha]
  have hpt : ∀ n, C.co (C.pt j' z) j n = (if n = 0 then 1 else 0) - g j n := by
    intro n
    show C.co (1 - C.toLr.of g) j n = _
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, hco, show (1 : K) = C.c 1 from (map_one _).symm, C.cs]
  refine ⟨fun hj => fun n => ?_, fun hj => fun n => ?_⟩
  · subst hj
    rw [hpt, hg, Pi.single_eq_same, PowerSeries.algebraMap_eq, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C, Pi.single_apply]
    rcases lt_trichotomy n (-1) with hn | hn | hn
    · rw [if_pos (show n + ((1 : ℕ) : ℤ) < 0 by omega), if_neg (show n ≠ 0 by omega), if_neg (show n ≠ -1 by omega), sub_zero]
    · subst hn; norm_num
    · have h1 : ¬ (n + ((1 : ℕ) : ℤ) < 0) := by omega
      have h2 := Int.toNat_of_nonneg (show 0 ≤ n + ((1 : ℕ) : ℤ) by omega)
      rw [if_neg h1, if_neg (show n ≠ -1 by omega), sub_zero]
      rcases eq_or_ne n 0 with h0 | h0
      · subst h0; norm_num
      · rw [if_neg h0, if_neg (show (n + ((1 : ℕ) : ℤ)).toNat ≠ 1 by omega),
          if_neg (show (n + ((1 : ℕ) : ℤ)).toNat ≠ 0 by omega), sub_zero]
  · rw [hpt, hg, Pi.single_eq_of_ne (Ne.symm hj), Pi.zero_apply, sub_zero, PowerSeries.coeff_one]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [if_neg (by omega), if_pos (by omega)]
    · subst hn; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end DiscFactorisationAssembly
end PadicSections.G.LocalCurveModels
