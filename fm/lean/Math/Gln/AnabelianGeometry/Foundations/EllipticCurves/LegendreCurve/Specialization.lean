import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.FourSquaresDescent
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreSpecialization
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem tr_inj {t : L} (ht : Transcendental K t) {f g : K[X]} (h : aeval t f = aeval t g) : f = g := by
  by_contra hne
  apply ht
  exact ⟨f - g, sub_ne_zero.mpr hne, by rw [map_sub, h, sub_self]⟩

theorem red_frac {t : L} (ht : Transcendental K t) (z : L) (hz : z ∈ IntermediateField.adjoin K {t}) :
    ∃ p q : K[X], q ≠ 0 ∧ IsCoprime p q ∧ z * aeval t q = aeval t p := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) z).mp hz
  by_cases hs : aeval t s = 0
  · refine ⟨0, 1, one_ne_zero, isCoprime_zero_left.mpr isUnit_one, ?_⟩
    rw [hrs, hs, div_zero, zero_mul, map_zero]
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  obtain ⟨p, q, hr, hq, hu⟩ := extract_gcd r s
  have hg : gcd r s ≠ 0 := by
    intro h; rw [gcd_eq_zero_iff] at h; exact hs0 h.2
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hs0 hq
  have hgt : aeval t (gcd r s) ≠ 0 := fun h => hg (tr_inj ht (h.trans (map_zero _).symm))
  have hqt : aeval t q ≠ 0 := fun h => hs (by rw [hq, map_mul, h, mul_zero])
  refine ⟨p, q, hq0, (gcd_isUnit_iff p q).mp hu, ?_⟩
  generalize gcd r s = g at hr hq hgt
  rw [hrs, hr, hq, map_mul, map_mul]
  field_simp

theorem sq_poly [IsAlgClosed K] {t : L} (ht : Transcendental K t) (hT : IntermediateField.adjoin K {t} = ⊤)
    (W : K[X]) (w : L) (hw : w ^ 2 = aeval t W) : ∃ R, W = R ^ 2 := by
  obtain ⟨r, s, hs0, hc, hrs⟩ := red_frac ht w (by rw [hT]; trivial)
  have e : r ^ 2 = W * s ^ 2 := tr_inj ht (by rw [map_pow, ← hrs, map_mul, map_pow, ← hw]; ring)
  have hd : s ∣ r := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp ⟨W, by rw [e]; ring⟩
  have hu : IsUnit s := hc.isUnit_of_dvd' hd dvd_rfl
  obtain ⟨c, hcu, hcs⟩ := Polynomial.isUnit_iff.mp hu
  have hc0 : c ≠ 0 := hcu.ne_zero
  refine ⟨r * C c⁻¹, ?_⟩
  rw [← hcs] at e
  have hcc : C c ^ 2 * C c⁻¹ ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, map_one]
  linear_combination -(C c⁻¹) ^ 2 * e - W * hcc

theorem part2 [IsAlgClosed K] (hF : IsFunField K L) {a : K} (ha : IsLegendreParameter a) (u : PtL a L) (t : L)
    (hT : IntermediateField.adjoin K {t} = ⊤) : ¬ PadicSections.G.LocalCurveModels.IsNonconstantPoint a u := by
  unfold PadicSections.G.LocalCurveModels.IsNonconstantPoint
  rw [not_not]
  have ht : Transcendental K t := by
    intro halg
    obtain ⟨x, hx, -⟩ := hF.2.1
    apply hx
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hxm : x ∈ IntermediateField.adjoin K {t} := by rw [hT]; trivial
    exact (IntermediateField.isAlgebraic_iff (x := (⟨x, hxm⟩ : IntermediateField.adjoin K {t}))).mp
      (Algebra.IsAlgebraic.isAlgebraic _)
  by_cases hu : u = 0
  · subst hu; exact ⟨0, by unfold PadicSections.G.LocalCurveModels.ct; exact im_of_zero _⟩
  obtain ⟨x, y, h, rfl⟩ := PadicSections.G.LegendreReduction.ex_some u hu
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1
  obtain ⟨p, qq, hq0, hpq, hx⟩ := red_frac ht x (by rw [hT]; trivial)
  have hA : algebraMap K L a = aeval t (C a) := (aeval_C t a).symm
  obtain ⟨R, hR⟩ := sq_poly ht hT (p * (p - qq) * (p - C a * qq) * qq) (y * aeval t qq ^ 2) (by
    simp only [map_mul, map_sub]; rw [← hA, ← hx]; linear_combination (aeval t qq) ^ 4 * q)
  have h2 : (2 : K) ≠ 0 := ha.1
  let l : Fin 4 → K := ![1, 0, 1, 1]
  let m : Fin 4 → K := ![0, 1, -1, -a]
  have hl := pw l m (show (1 : K) * 1 - 0 * 0 ≠ 0 by norm_num) (show (1 : K) * (-1) - 1 * 0 ≠ 0 by norm_num)
    (show (1 : K) * (-a) - 1 * 0 ≠ 0 by intro e; apply ha.2.1; linear_combination -e)
    (show (0 : K) * (-1) - 1 * 1 ≠ 0 by norm_num) (show (0 : K) * (-a) - 1 * 1 ≠ 0 by norm_num)
    (show (1 : K) * (-a) - 1 * (-1) ≠ 0 by intro e; apply ha.2.2; linear_combination -e)
  have f0 : C (l 0) * p + C (m 0) * qq = p := by simp [l, m]
  have f1 : C (l 1) * p + C (m 1) * qq = qq := by simp [l, m]
  have f2 : C (l 2) * p + C (m 2) * qq = p - qq := by simp [l, m]; ring
  have f3 : C (l 3) * p + C (m 3) * qq = p - C a * qq := by simp [l, m]; ring
  have cp : ∀ i j : Fin 4, i ≠ j → IsCoprime (C (l i) * p + C (m i) * qq) (C (l j) * p + C (m j) * qq) :=
    fun i j hij => cop_comb hpq _ _ _ _ (hl i j hij)
  have c01 : IsCoprime p qq := by have := cp 0 1 (by decide); rwa [f0, f1] at this
  have c02 : IsCoprime p (p - qq) := by have := cp 0 2 (by decide); rwa [f0, f2] at this
  have c03 : IsCoprime p (p - C a * qq) := by have := cp 0 3 (by decide); rwa [f0, f3] at this
  have c12 : IsCoprime qq (p - qq) := by have := cp 1 2 (by decide); rwa [f1, f2] at this
  have c13 : IsCoprime qq (p - C a * qq) := by have := cp 1 3 (by decide); rwa [f1, f3] at this
  have c23 : IsCoprime (p - qq) (p - C a * qq) := by have := cp 2 3 (by decide); rwa [f2, f3] at this
  obtain ⟨S0, hS0⟩ := sq_of_mul (R := R) (IsCoprime.mul_right (IsCoprime.mul_right c01 c02) c03) (by linear_combination hR)
  obtain ⟨S1, hS1⟩ := sq_of_mul (R := R) (IsCoprime.mul_right (IsCoprime.mul_right c01.symm c12) c13) (by linear_combination hR)
  obtain ⟨S2, hS2⟩ := sq_of_mul (R := R) (IsCoprime.mul_right (IsCoprime.mul_right c02.symm c12.symm) c23) (by linear_combination hR)
  obtain ⟨S3, hS3⟩ := sq_of_mul (R := R) (IsCoprime.mul_right (IsCoprime.mul_right c03.symm c13.symm) c23.symm) (by linear_combination hR)
  obtain ⟨dp, dq⟩ := descent h2 _ p qq le_rfl hpq l m hl (fun i => match i with
    | 0 => ⟨S0, by rw [f0]; exact hS0⟩
    | 1 => ⟨S1, by rw [f1]; exact hS1⟩
    | 2 => ⟨S2, by rw [f2]; exact hS2⟩
    | 3 => ⟨S3, by rw [f3]; exact hS3⟩)
  rw [eq_C_of_natDegree_eq_zero dp, eq_C_of_natDegree_eq_zero dq, aeval_C, aeval_C] at hx
  have hq00 : qq.coeff 0 ≠ 0 := by
    intro e; apply hq0; rw [eq_C_of_natDegree_eq_zero dq, e, map_zero]
  have hqL : algebraMap K L (qq.coeff 0) ≠ 0 := (_root_.map_ne_zero _).mpr hq00
  have hx0 : x = algebraMap K L (p.coeff 0 / qq.coeff 0) := by
    rw [map_div₀, ← hx]; field_simp
  generalize p.coeff 0 / qq.coeff 0 = x0 at hx0
  subst hx0
  have halg : IsAlgebraic K y := ⟨X ^ 2 - C (x0 * (x0 - 1) * (x0 - a)), X_pow_sub_C_ne_zero (by norm_num) _, by
    rw [map_sub, map_pow, aeval_X, aeval_C, q]; simp only [map_mul, map_sub, map_one]; ring⟩
  obtain ⟨y0, hy0⟩ := hF.2.2 y halg
  subst hy0
  have eq0 : y0 ^ 2 = x0 * (x0 - 1) * (x0 - a) := (algebraMap K L).injective (by
    simp only [map_pow, map_mul, map_sub, map_one]; exact q)
  have h0 := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ ha eq0
  refine ⟨Point.some x0 y0 h0, ?_⟩
  unfold PadicSections.G.LocalCurveModels.ct
  exact im_some _ h0 h rfl rfl (fun c hc => hc.symm) (fun c hc => hc.symm)

theorem _root_.PadicSections.G.LocalCurveModels.H.pointMapFibreStatement_holds : PadicSections.G.LocalCurveModels.H.PointMapFibreStatement := by
  intro K L _ _ _ _ a hF ha u
  refine ⟨part1 hF ha u, fun t ht => part2 hF ha u t ht, fun L' _ _ e => ⟨fun v => mp_add e ha u v,
    fun Q Q' hQ => vp_mp_eq_of_comap_eq e ha u Q Q' hQ⟩⟩

end PadicSections.G.LegendreSpecialization
