import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.ValuationAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.FiniteUniformizer
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ArtinSchreierPoleOrder
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral PadicSections.G.ArtinSchreierPicard.FiniteUniformizer

theorem norm_identity_artinSchreier_charP {R : Type} [CommRing R] {l : ℕ} [Fact l.Prime] [CharP R l] (hodd : l % 2 = 1)
    (x y α β : R) (hy : y ^ 2 = x ^ l - x) (hβ : β ^ 2 = α ^ l - α) :
    (y * β ^ l - (α ^ l - x) ^ ((l + 1) / 2)) * (-(y * β ^ l) - (α ^ l - x) ^ ((l + 1) / 2)) =
      ((α ^ l) ^ l - x) * (α - x) ^ l := by
  have hX : ((α ^ l - x) ^ ((l + 1) / 2)) ^ 2 = (α ^ l - x) ^ l * (α ^ l - x) := by
    rw [← pow_mul, ← pow_succ]; congr 1; omega
  have e1 : (α ^ l - x) ^ l = (α ^ l) ^ l - x ^ l := by rw [sub_pow_char]
  have e3 : (α - x) ^ l = α ^ l - x ^ l := by rw [sub_pow_char]
  have hB : (β ^ l) ^ 2 = (α ^ l) ^ l - α ^ l := by
    rw [← pow_mul, mul_comm, pow_mul, hβ, sub_pow_char]
  linear_combination hX + (α ^ l - x) * e1 - (β ^ l) ^ 2 * hy - (x ^ l - x) * hB - ((α ^ l) ^ l - x) * e3

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def fF (l : ℕ) (Y w : F) (a b : k) : F :=
  Y * algebraMap k F (b ^ l) - (algebraMap k F (a ^ l) - w) ^ ((l + 1) / 2)

def gF (l : ℕ) (Y w : F) (a b : k) : F :=
  -(Y * algebraMap k F (b ^ l)) - (algebraMap k F (a ^ l) - w) ^ ((l + 1) / 2)

theorem odd_l {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) : l % 2 = 1 :=
  Nat.odd_iff.1 (hA.1.odd_of_ne_two hA.2.1)

theorem norm_eq {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a b : k) (hab : b ^ 2 = a ^ l - a) :
    fF l Y w a b * gF l Y w a b = (algebraMap k F ((a ^ l) ^ l) - w) * (algebraMap k F a - w) ^ l := by
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  have : CharP F l := charP_of_injective_algebraMap (algebraMap k F).injective l
  have h := norm_identity_artinSchreier_charP (odd_l hA) w Y (algebraMap k F a) (algebraMap k F b) hA.2.2.2.2.2.2.symm
    (by rw [← map_pow, hab, map_sub, map_pow])
  simp only [fF, gF, map_pow]
  exact h

theorem fF_ne_of_artinSchreier {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a b : k) (hab : b ^ 2 = a ^ l - a) :
    fF l Y w a b ≠ 0 := by
  intro h0
  have h := norm_eq hA a b hab
  rw [h0, zero_mul] at h
  have hw : ∀ c : k, algebraMap k F c - w ≠ 0 := fun c e => hA.2.2.2.2.1 (by
    rw [sub_eq_zero] at e; rw [← e]; exact isAlgebraic_algebraMap c)
  exact mul_ne_zero (hw _) (pow_ne_zero _ (hw a)) h.symm

theorem val_f {l : ℕ} {Y w : F} {U : HPlace k F} {c d : k} (a b : k) (hY : Val U Y c) (hw : Val U w d) :
    Val U (fF l Y w a b) (c * b ^ l - (a ^ l - d) ^ ((l + 1) / 2)) :=
  v_sub (v_mul hY (v_const U _)) (v_pow (v_sub (v_const U _) hw) _)

theorem val_g {l : ℕ} {Y w : F} {U : HPlace k F} {c d : k} (a b : k) (hY : Val U Y c) (hw : Val U w d) :
    Val U (gF l Y w a b) (-(c * b ^ l) - (a ^ l - d) ^ ((l + 1) / 2)) :=
  v_sub (v_neg (v_mul hY (v_const U _))) (v_pow (v_sub (v_const U _) hw) _)

theorem artinSchreier_not_mem_place {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (hU : Y ∉ U.1) : w ∉ U.1 := by
  intro hw
  apply hU
  have h2 : Y ^ 2 ∈ U.1 := by rw [← hA.2.2.2.2.2.2]; exact sub_mem (pow_mem hw l) hw
  by_contra hY
  have h1 : 1 < U.1.valuation Y := by rw [← not_le, U.1.valuation_le_one_iff]; exact hY
  have := (U.1.valuation_le_one_iff _).2 h2
  rw [map_pow] at this
  exact absurd this (not_le.2 (one_lt_pow₀ h1 two_ne_zero))

theorem inf_f {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a b : k) (U : HPlace k F) (hU : Y ∉ U.1)
    (π : F) (hπ : IsUnif U π) :
    U.1.valuation (fF l Y w a b) = U.1.valuation π ^ (-((l : ℤ) + 1)) := by
  have hw := artinSchreier_not_mem_place hA U hU
  have hw1 : 1 < U.1.valuation w := by rw [← not_le, U.1.valuation_le_one_iff]; exact hw
  have hl := hA.1.two_le
  have hY2 : U.1.valuation Y ^ 2 = U.1.valuation w ^ l := by
    have h2 : U.1.valuation w < U.1.valuation (w ^ l) := by
      rw [map_pow]; exact lt_self_pow₀ hw1 (by omega)
    have := Valuation.map_sub_eq_of_lt_left U.1.valuation h2
    rw [hA.2.2.2.2.2.2, map_pow, map_pow] at this
    exact this
  have hX : U.1.valuation (algebraMap k F (a ^ l) - w) = U.1.valuation w := by
    rw [Valuation.map_sub_swap]; exact ArtinSchreierValuations.valuation_sub_const_of_not_mem U w hw _
  have ho := odd_l hA
  have hYlt : U.1.valuation Y < U.1.valuation w ^ ((l + 1) / 2) := by
    by_contra hc
    push Not at hc
    have h3 := pow_le_pow_left₀ zero_le hc 2
    rw [hY2, ← pow_mul, show (l + 1) / 2 * 2 = l + 1 by omega] at h3
    exact absurd h3 (not_le.2 (pow_lt_pow_right₀ hw1 (by omega)))
  have hlt : U.1.valuation (Y * algebraMap k F (b ^ l)) <
      U.1.valuation ((algebraMap k F (a ^ l) - w) ^ ((l + 1) / 2)) := by
    rw [map_pow U.1.valuation, hX, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) hYlt
    exact (U.1.valuation_le_one_iff _).2 (U.2.1 _)
  have e : fF l Y w a b = -((algebraMap k F (a ^ l) - w) ^ ((l + 1) / 2) - Y * algebraMap k F (b ^ l)) := by
    simp only [fF]; ring
  rw [e, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt, map_pow U.1.valuation, hX,
    ValuationAtInfinity.inf_w hA U hU π hπ, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  omega
end PadicSections.G.ArtinSchreierPicard.ArtinSchreierPoleOrder
