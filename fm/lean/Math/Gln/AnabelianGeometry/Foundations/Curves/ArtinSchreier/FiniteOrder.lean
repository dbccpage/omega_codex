import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.PoleOrder
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.OrderAtFinitePlace
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral PadicSections.G.ArtinSchreierPicard.FiniteUniformizer PadicSections.G.ArtinSchreierPicard.ArtinSchreierPoleOrder

variable {k : Type} [Field k]

theorem mul_pow_sub_pow_half_eq_zero_of_sq_eq {l : ℕ} (ho : l % 2 = 1) (a b : k) (hab : b ^ 2 = a ^ l - a) :
    b * b ^ l - (a ^ l - a) ^ ((l + 1) / 2) = 0 := by
  rw [← hab, ← pow_mul, show 2 * ((l + 1) / 2) = l + 1 by omega, pow_succ]; ring

theorem kP' {l : ℕ} [Fact l.Prime] [CharP k l] (ho : l % 2 = 1) (a b : k) (hab : b ^ 2 = a ^ l - a) :
    (-1 : k) ^ ((l + 1) / 2) * (b ^ l) ^ l * b ^ l - (a ^ l - (a ^ l) ^ l) ^ ((l + 1) / 2) = 0 := by
  have e0 : (b ^ l) ^ 2 = (a ^ l) ^ l - a ^ l := by
    rw [← pow_mul, mul_comm, pow_mul, hab, sub_pow_char]
  have e : a ^ l - (a ^ l) ^ l = -(b ^ l) ^ 2 := by linear_combination e0
  have e2 : ((b ^ l) ^ 2) ^ ((l + 1) / 2) = (b ^ l) ^ l * b ^ l := by
    rw [← pow_mul, show 2 * ((l + 1) / 2) = l + 1 by omega, pow_succ]
  rw [e, neg_pow ((b ^ l) ^ 2), e2]; ring

variable {F : Type} [Field F] [Algebra k F]

theorem cancel {b c e : k} {l : ℕ} (hb : b ≠ 0) (h : c * b ^ l = e * b ^ l) : c = e :=
  mul_right_cancel₀ (pow_ne_zero _ hb) h

theorem order_at_finite_place_of_coeff_ne_zero {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a b : k) (hab : b ^ 2 = a ^ l - a) (hb : b ≠ 0)
    (P P' U : HPlace k F) (hP : Val P Y b ∧ Val P w a)
    (hP' : Val P' Y ((-1 : k) ^ ((l + 1) / 2) * (b ^ l) ^ l) ∧ Val P' w ((a ^ l) ^ l))
    (hYU : Y ∈ U.1) (π : F) (hπ : IsUnif U π) :
    U.1.valuation (fF l Y w a b) =
      U.1.valuation π ^ ((if P = U then (l : ℤ) else 0) + (if P' = U then 1 else 0)) := by
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  have ho := odd_l hA
  obtain ⟨c, d, hc, hd⟩ := coords hA U hYU
  have hr := rel hA hc hd
  have hvf := val_f (l := l) a b hc hd
  have uP := (sp hA P b a hP.1 hP.2).2
  have uP' := (sp hA P' _ _ hP'.1 hP'.2).2
  have kp := mul_pow_sub_pow_half_eq_zero_of_sq_eq ho a b hab
  have kp' := kP' ho a b hab
  by_cases hr0 : c * b ^ l - (a ^ l - d) ^ ((l + 1) / 2) = 0
  · have hX : (a ^ l - d) ^ ((l + 1) / 2) = c * b ^ l := (sub_eq_zero.1 hr0).symm
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hX
      have h2 : a ^ l = d := sub_eq_zero.1 ((pow_eq_zero_iff (show (l + 1) / 2 ≠ 0 by omega)).1 hX)
      have h3 : (b ^ 2) ^ l = 0 := by
        rw [hab, sub_pow_char, h2, hr]; ring
      exact hb (pow_eq_zero_iff two_ne_zero |>.1 (pow_eq_zero_iff hA.1.ne_zero |>.1 h3))
    have hvg : U.1.valuation (gF l Y w a b) = 1 := by
      refine v_one (val_g a b hc hd) ?_
      rw [hX, ← neg_add', ← two_mul, neg_ne_zero]
      exact mul_ne_zero (two_ne hA) (mul_ne_zero hc0 (pow_ne_zero _ hb))
    have hvf' : U.1.valuation (fF l Y w a b) =
        U.1.valuation (algebraMap k F ((a ^ l) ^ l) - w) * U.1.valuation (algebraMap k F a - w) ^ l := by
      rw [← map_pow U.1.valuation, ← map_mul, ← norm_eq hA a b hab, map_mul, hvg, mul_one]
    have hkN := norm_identity_artinSchreier_charP (R := k) ho d c a b hr.symm hab
    rw [hr0, zero_mul] at hkN
    have hπ0 : U.1.valuation π ≠ 0 := Voc_unif_ne_zero U hπ
    by_cases had : d = a
    · subst had
      have hcb : c = b := cancel (l := l) hb (by rw [← hX]; linear_combination -kp)
      subst hcb
      have hUP : U = P := uP U hc hd
      subst hUP
      have h1 : U.1.valuation (algebraMap k F d - w) = U.1.valuation π := by
        rw [Valuation.map_sub_swap]; exact vw1 hA hc hd hc0 π hπ
      rw [hvf', h1, if_pos rfl]
      by_cases hq : (d ^ l) ^ l = d
      · have hP'U : P' = U := by
          refine (uP' U ?_ ?_).symm
          · have : (-1 : k) ^ ((l + 1) / 2) * (c ^ l) ^ l = c := by
              refine cancel (l := l) hb ?_
              rw [hq] at kp'
              linear_combination kp' - kp
            rw [this]; exact hc
          · rw [hq]; exact hd
        rw [hq, h1, if_pos hP'U, zpow_add₀ hπ0, zpow_natCast, zpow_one, mul_comm]
      · have h2 : U.1.valuation (algebraMap k F ((d ^ l) ^ l) - w) = 1 :=
          v_one (v_sub (v_const U _) hd) (sub_ne_zero.2 hq)
        have hP'U : P' ≠ U := fun e => hq (v_uniq (e ▸ hP'.2) hd)
        rw [h2, one_mul, if_neg hP'U, add_zero, zpow_natCast]
    · have hd' : (a ^ l) ^ l = d := by
        rcases mul_eq_zero.1 hkN.symm with h | h
        · exact sub_eq_zero.1 h
        · exact absurd (sub_eq_zero.1 (pow_eq_zero_iff hA.1.ne_zero |>.1 h)).symm had
      have hcε : c = (-1 : k) ^ ((l + 1) / 2) * (b ^ l) ^ l := by
        refine cancel (l := l) hb ?_
        rw [← hX, ← hd']
        linear_combination -kp'
      have hUP' : U = P' := uP' U (hcε ▸ hc) (hd' ▸ hd)
      subst hUP'
      have hPU : P ≠ U := fun e => had (v_uniq hd (e ▸ hP.2))
      have h1 : U.1.valuation (algebraMap k F a - w) = 1 :=
        v_one (v_sub (v_const U _) hd) (sub_ne_zero.2 (Ne.symm had))
      have h2 : U.1.valuation (algebraMap k F ((a ^ l) ^ l) - w) = U.1.valuation π := by
        rw [hd', Valuation.map_sub_swap]; exact vw1 hA hc hd hc0 π hπ
      rw [hvf', h1, h2, one_pow, mul_one, if_neg hPU, if_pos rfl, zero_add, zpow_one]
  · have h1 : U.1.valuation (fF l Y w a b) = 1 := v_one hvf hr0
    have hPU : P ≠ U := by
      rintro rfl
      have e1 := v_uniq hc hP.1
      have e2 := v_uniq hd hP.2
      subst e1; subst e2
      exact hr0 (by linear_combination kp)
    have hP'U : P' ≠ U := by
      rintro rfl
      have e1 := v_uniq hc hP'.1
      have e2 := v_uniq hd hP'.2
      subst e1; subst e2
      exact hr0 (by linear_combination kp')
    rw [h1, if_neg hPU, if_neg hP'U, add_zero, zpow_zero]
end PadicSections.G.ArtinSchreierPicard.OrderAtFinitePlace
