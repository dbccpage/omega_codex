import Gln.ForMathlib.NumberField.House.Bounds
import Gln.ForMathlib.NumberField.Prime.PadicPoint
import Gln.ForMathlib.Probability.UniformLatticeBox
later_mathlib

open NumberField Module LatticeBox
open scoped NNReal

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {κ : Type} [Fintype κ]

theorem house_sum_smul_le {y : κ → L} {c : κ → ℚ} {q : ℝ} (hc : ∀ k, |(c k : ℝ)| ≤ q) :
    house (∑ k, c k • y k) ≤ (∑ k, house (y k)) * q := by
  have term_le (k) : house (c k • y k) ≤ house (y k) * q := by
    grw [house, map_rat_smul, norm_smul_le, show ‖c k‖ ≤ q from hc k, mul_comm, house]
  grw [house_sum_le_sum_house, term_le, ← Finset.sum_mul]

theorem house_le_of_abs_repr_le {ω : Basis κ ℤ (𝓞 L)} {q : ℝ} {x : 𝓞 L}
    (hx : ∀ k, |(ω.repr x k : ℝ)| ≤ q) :
    house (x : L) ≤ (∑ k, house (ω k : L)) * q := by
  have expand : (x : L) = ∑ k, ω.repr x k • (ω k : L) := mod_cast (ω.sum_repr x).symm
  simpa [expand, Int.cast_smul_eq_zsmul] using
    house_sum_smul_le (y := fun k ↦ (ω k : L)) (c := (ω.repr x ·)) (mod_cast hx)

theorem exists_house_sub_le (ω : Basis κ ℤ (𝓞 L)) (x : L) :
    ∃ z : 𝓞 L, house (x - z) ≤ ∑ k, house (ω k : L) := by
  obtain ⟨c, rfl⟩ := (ω.localizationLocalization ℚ (nonZeroDivisors ℤ) L).equivFun.symm.surjective x
  use ∑ k, ⌊c k⌋ • ω k
  calc _ = house (∑ k, Int.fract (c k) • (ω k : L)) := by
        simp [Int.fract, sub_smul, Int.cast_smul_eq_zsmul, -Int.self_sub_floor]
    _ ≤ _ := (house_sum_smul_le fun k ↦ by simp [Int.abs_fract, (Int.fract_lt_one _).le]).trans_eq
        (mul_one _)

theorem exists_map_eq_house_le [Nonempty κ] (ω : Basis κ ℤ (𝓞 L)) {R : Type} [CommRing R]
    [Fintype R] (π : 𝓞 L →+* R) {t : ℝ} (one_le : 1 ≤ t)
    (le : Fintype.card R ≤ t ^ Fintype.card κ) (x : 𝓞 L) :
    ∃ y, π y = π x ∧ house (y : L) ≤ (2 * ∑ k, house (ω k : L)) ^ 2 * t := by
  set s := ∑ k, house (ω k : L)
  have nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ => house_nonneg _
  have lt : (Fintype.card R : ℝ) < (⌊t⌋₊ + 1) ^ Fintype.card κ := by
    grw [le, ← Nat.lt_floor_add_one]
  have short {q} [NeZero q] (u : κ → ZMod q) : house (↑(boxRep ω u) : L) ≤ s * q :=
    house_le_of_abs_repr_le (abs_repr_boxRep_le ω u)
  classical
  obtain ⟨u, u', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (π <| boxRep (q := ⌊t⌋₊ + 1) ω ·)
    (by simpa using mod_cast lt)
  let a := boxRep ω u - boxRep ω u'
  have a_le : house (a : L) ≤ s * (t + t) + s * (t + t) := by
    grw [show (a : L) = ↑(boxRep ω u) - ↑(boxRep ω u') from rfl, house_sub_le, short, short, Nat.cast_succ,
      Nat.floor_le (by positivity), one_le]
  have a_ne : (a : L) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.2 (sub_ne_zero.2 ((boxRep_injective ω _).ne ne))
  obtain ⟨z, z_le⟩ := exists_house_sub_le ω (x / a)
  refine ⟨x - a * z, by simp [a, same], ?_⟩
  calc _ = house (a * (x / a - z) : L) := by simp [mul_sub, mul_div_cancel₀ _ a_ne]
    _ ≤ (s * (t + t) + s * (t + t)) * s := by
        grw [house_mul_le, a_le, z_le]
        exact house_nonneg _
    _ = _ := by ring

theorem exists_toZModPow_smul_eq [IsGalois ℚ L] [DecidableEq Gal(L/ℚ)] (ω : Basis Gal(L/ℚ) ℤ (𝓞 L))
    (v : PadicPoint (𝓞 L)) {e : Gal(L/ℚ) → ℕ} {N : ℝ≥0}
    (sum_le : ∑ τ, e τ ≤ (N : ℝ) * Fintype.card Gal(L/ℚ)) (z : ∀ τ, ZMod (v.p ^ e τ)) :
    ∃ y : 𝓞 L, (∀ τ, v.toZModPow (e τ) (τ • y) = z τ) ∧
      house (y : L) ≤ (2 * ∑ k, house (ω k : L)) ^ 2 * Real.exp (N * Real.log v.p) := by
  obtain ⟨x, rfl⟩ := v.surjective_toZModPow_smul e z
  let π := RingHom.pi fun τ => (v.toZModPow (e τ)).comp (MulSemiringAction.toRingHom _ _ τ)
  refine (exists_map_eq_house_le ω π (Real.one_le_exp (by positivity)) ?_ x).imp fun _ =>
    .imp_left congrFun
  grw [← Real.exp_nat_mul, ← mul_assoc, mul_comm _ (N : ℝ), ← sum_le, Real.exp_nat_mul]
  simp [Real.exp_log, v.prime.out.pos, Finset.prod_pow_eq_pow_sum]

end FiltrationCone
