import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracMeasureEstimates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open Classical

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]

def diracPoly (P : Par N) (F : Model 𝔈 K) (h e : ℕ) (k : GL (Fin N) K × GL (Fin N) K × GL (Fin N) K) : (NormalClosureIntegers K)[X] :=
  (if k.2.1 ∈ nearCen N F h then nearPolynomial P k.2.1 e else 0) * nearPolynomial P k.2.2 e

def diracT (P : Par N) (F : Model 𝔈 K) (h e : ℕ) (d₁ d₂ : GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p])
    (e₁ e₂ : GL (Fin N) K →₀ ℂ_[p]) : Finset (GL (Fin N) K × (NormalClosureIntegers K)[X]) :=
  (diracIdx d₁ d₂ e₁ e₂).image fun k => (k.1, diracPoly P F h e k)

def diracC (P : Par N) (F : Model 𝔈 K) (h e : ℕ) (d₁ d₂ : GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p])
    (e₁ e₂ : GL (Fin N) K →₀ ℂ_[p]) (t : GL (Fin N) K × (NormalClosureIntegers K)[X]) : ℂ_[p] :=
  ∑ k ∈ diracIdx d₁ d₂ e₁ e₂ with (k.1, diracPoly P F h e k) = t, diracCoef d₁ d₂ e₁ e₂ k

theorem sum_diracT {M : Type} [AddCommGroup M] (P : Par N) (F : Model 𝔈 K) (h e : ℕ)
    (d₁ d₂ : GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p]) (e₁ e₂ : GL (Fin N) K →₀ ℂ_[p])
    (Gm : GL (Fin N) K × (NormalClosureIntegers K)[X] → ℂ_[p] →+ M) :
    ∑ t ∈ diracT P F h e d₁ d₂ e₁ e₂, Gm t (diracC P F h e d₁ d₂ e₁ e₂ t) =
      ∑ q ∈ d₁.support ×ˢ e₁.support, Gm (q.1.1, diracPoly P F h e (q.1.1, q.1.2, q.2)) (d₁ q.1 * e₁ q.2) -
        ∑ q ∈ d₂.support ×ˢ e₂.support, Gm (q.2, diracPoly P F h e (q.2, q.1.2, q.1.1)) (d₂ q.1 * e₂ q.2) := by
  unfold diracT diracC
  rw [sum_image_fiber]
  exact sum_diracIdx d₁ d₂ e₁ e₂ (fun k => Gm (k.1, diracPoly P F h e k))

theorem diracPoly_dvd {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [PComplete p R] (P : Par N) (F : Model 𝔈 K)
    (h e : ℕ) (k : GL (Fin N) K × GL (Fin N) K × GL (Fin N) K) :
    (p : R) ^ e ∣ (nearCen N F h).indicator (P.hiIn R) k.2.1 * P.hiIn R k.2.2 -
      algebraMap (NormalClosureIntegers K)[X] R (diracPoly P F h e k) := by
  unfold diracPoly
  rw [map_mul]
  by_cases hk : k.2.1 ∈ nearCen N F h
  · rw [Set.indicator_of_mem hk, if_pos hk]
    have h1 := pow_dvd_hiIn_sub_nearPolynomial (R := R) P k.2.1 e
    have h2 := pow_dvd_hiIn_sub_nearPolynomial (R := R) P k.2.2 e
    have hr : P.hiIn R k.2.1 * P.hiIn R k.2.2 -
        algebraMap (NormalClosureIntegers K)[X] R (nearPolynomial P k.2.1 e) * algebraMap (NormalClosureIntegers K)[X] R (nearPolynomial P k.2.2 e) =
        P.hiIn R k.2.1 * (P.hiIn R k.2.2 - algebraMap (NormalClosureIntegers K)[X] R (nearPolynomial P k.2.2 e)) +
          (P.hiIn R k.2.1 - algebraMap (NormalClosureIntegers K)[X] R (nearPolynomial P k.2.1 e)) * algebraMap (NormalClosureIntegers K)[X] R (nearPolynomial P k.2.2 e) := by
      ring
    rw [hr]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)
  · simp [Set.indicator, hk]

theorem diracPoly_near (P : Par N) (F : Model 𝔈 K) (h e : ℕ) (k : GL (Fin N) K × GL (Fin N) K × GL (Fin N) K)
    {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) :
    ‖Polynomial.aeval w (diracPoly P F h e k) - (nearCen N F h).indicator (P.hi w) k.2.1 * P.hi w k.2.2‖ ≤
      3 * (p : ℝ)⁻¹ ^ e := by
  have hε0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ e := by positivity
  have hε1 : (p : ℝ)⁻¹ ^ e ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  have hb := near_sub (near_nearPolynomial P k.2.2 e) hw
  have hbn : ‖Polynomial.aeval w (nearPolynomial P k.2.2 e)‖ ≤ 1 := WeightCharacter.norm_aeval hw _
  unfold diracPoly
  rw [map_mul]
  by_cases hk : k.2.1 ∈ nearCen N F h
  · rw [Set.indicator_of_mem hk, if_pos hk]
    have ha := near_sub (near_nearPolynomial P k.2.1 e) hw
    have han : ‖Polynomial.aeval w (nearPolynomial P k.2.1 e)‖ ≤ 1 := WeightCharacter.norm_aeval hw _
    set a := Polynomial.aeval w (nearPolynomial P k.2.1 e)
    set b' := Polynomial.aeval w (nearPolynomial P k.2.2 e)
    have hr : a * b' - P.hi w k.2.1 * P.hi w k.2.2 =
        (a - P.hi w k.2.1) * b' + a * (b' - P.hi w k.2.2) - (a - P.hi w k.2.1) * (b' - P.hi w k.2.2) := by ring
    rw [hr]
    calc ‖(a - P.hi w k.2.1) * b' + a * (b' - P.hi w k.2.2) - (a - P.hi w k.2.1) * (b' - P.hi w k.2.2)‖
        ≤ ‖a - P.hi w k.2.1‖ * ‖b'‖ + ‖a‖ * ‖b' - P.hi w k.2.2‖ + ‖a - P.hi w k.2.1‖ * ‖b' - P.hi w k.2.2‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
            (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ (p : ℝ)⁻¹ ^ e * 1 + 1 * (p : ℝ)⁻¹ ^ e + (p : ℝ)⁻¹ ^ e * 1 := by
          exact add_le_add (add_le_add (mul_le_mul ha hbn (norm_nonneg _) hε0)
            (mul_le_mul han hb (norm_nonneg _) zero_le_one)) (mul_le_mul ha (hb.trans hε1) (norm_nonneg _) hε0)
      _ = 3 * (p : ℝ)⁻¹ ^ e := by ring
  · simp [Set.indicator, hk]

theorem dirac_three (P : Par N) (F : Model 𝔈 K) (h : ℕ) {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) (v : GL (Fin N) K → ℂ_[p])
    (hv : ∀ x, ‖v x‖ ≤ 1) (d₁ d₂ : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p])) (e₁ e₂ : ℕ → (GL (Fin N) K →₀ ℂ_[p]))
    (prec : ℕ → ℕ)
    (hprec : ∀ n, ((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, ‖d₁ n q.1 * e₁ n q.2‖) +
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, ‖d₂ n q.1 * e₂ n q.2‖) * (3 * (p : ℝ)⁻¹ ^ prec n) ≤ 1 / ((n : ℝ) + 1))
    {L₁ L₂ L₃ L₄ : ℂ_[p]}
    (h1 : Tendsto (fun n => (d₁ n).sum fun k z => z * (v k.1 * (nearCen N F h).indicator (P.hi w) k.2)) atTop (𝓝 L₁))
    (h2 : Tendsto (fun n => (e₁ n).sum fun x z => z * P.hi w x) atTop (𝓝 L₂))
    (h3 : Tendsto (fun n => (d₂ n).sum fun k z => z * (P.hi w k.1 * (nearCen N F h).indicator (P.hi w) k.2)) atTop
      (𝓝 L₃))
    (h4 : Tendsto (fun n => (e₂ n).sum fun x z => z * v x) atTop (𝓝 L₄)) :
    Tendsto (fun n => ∑ t ∈ diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
      diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n) t * (Polynomial.aeval w t.2 * v t.1)) atTop
      (𝓝 (L₁ * L₂ - L₃ * L₄)) := by
  have hp1 : Tendsto (fun n => ∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support,
      (d₁ n q.1 * e₁ n q.2) * ((v q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * P.hi w q.2)) atTop (𝓝 (L₁ * L₂)) :=
    (h1.mul h2).congr fun n => by
      have := sum_prod_smul (A := ℂ_[p]) (d₁ n).support (e₁ n).support (fun k => d₁ n k) (fun x => e₁ n x)
        (fun k => v k.1 * (nearCen N F h).indicator (P.hi w) k.2) (fun x => P.hi w x)
      simp only [smul_eq_mul] at this
      exact this.symm
  have hp2 : Tendsto (fun n => ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support,
      (d₂ n q.1 * e₂ n q.2) * ((P.hi w q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * v q.2)) atTop
      (𝓝 (L₃ * L₄)) :=
    (h3.mul h4).congr fun n => by
      have := sum_prod_smul (A := ℂ_[p]) (d₂ n).support (e₂ n).support (fun k => d₂ n k) (fun x => e₂ n x)
        (fun k => P.hi w k.1 * (nearCen N F h).indicator (P.hi w) k.2) (fun x => v x)
      simp only [smul_eq_mul] at this
      exact this.symm
  have hcol : ∀ n, ∑ t ∈ diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
      diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n) t * (Polynomial.aeval w t.2 * v t.1) =
      (∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, (d₁ n q.1 * e₁ n q.2) *
        (Polynomial.aeval w (diracPoly P F h (prec n) (q.1.1, q.1.2, q.2)) * v q.1.1)) -
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, (d₂ n q.1 * e₂ n q.2) *
        (Polynomial.aeval w (diracPoly P F h (prec n) (q.2, q.1.2, q.1.1)) * v q.2) :=
    fun n => sum_diracT (M := ℂ_[p]) P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n)
      (fun t => AddMonoidHom.mulRight (Polynomial.aeval w t.2 * v t.1))
  have herr : ∀ n, ‖(∑ t ∈ diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
      diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n) t * (Polynomial.aeval w t.2 * v t.1)) -
      ((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support,
        (d₁ n q.1 * e₁ n q.2) * ((v q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * P.hi w q.2)) -
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support,
        (d₂ n q.1 * e₂ n q.2) * ((P.hi w q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * v q.2))‖ ≤
      1 / ((n : ℝ) + 1) := by
    intro n
    rw [hcol n, sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (norm_sub_le _ _).trans (le_trans ?_ (hprec n))
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    refine add_le_add (norm_sum_le_of_le _ fun q _ => ?_) (norm_sum_le_of_le _ fun q _ => ?_)
    · have hn := diracPoly_near P F h (prec n) (q.1.1, q.1.2, q.2) hw
      have hr : (d₁ n q.1 * e₁ n q.2) * (Polynomial.aeval w (diracPoly P F h (prec n) (q.1.1, q.1.2, q.2)) * v q.1.1) -
          (d₁ n q.1 * e₁ n q.2) * ((v q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * P.hi w q.2) =
          (d₁ n q.1 * e₁ n q.2) * (v q.1.1 * (Polynomial.aeval w (diracPoly P F h (prec n) (q.1.1, q.1.2, q.2)) -
            (nearCen N F h).indicator (P.hi w) q.1.2 * P.hi w q.2)) := by ring
      rw [hr]
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (norm_mul_le _ _).trans ?_
      calc ‖v q.1.1‖ * _ ≤ 1 * (3 * (p : ℝ)⁻¹ ^ prec n) := mul_le_mul (hv _) hn (norm_nonneg _) zero_le_one
        _ = 3 * (p : ℝ)⁻¹ ^ prec n := one_mul _
    · have hn := diracPoly_near P F h (prec n) (q.2, q.1.2, q.1.1) hw
      have hr : (d₂ n q.1 * e₂ n q.2) * (Polynomial.aeval w (diracPoly P F h (prec n) (q.2, q.1.2, q.1.1)) * v q.2) -
          (d₂ n q.1 * e₂ n q.2) * ((P.hi w q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * v q.2) =
          (d₂ n q.1 * e₂ n q.2) * (v q.2 * (Polynomial.aeval w (diracPoly P F h (prec n) (q.2, q.1.2, q.1.1)) -
            (nearCen N F h).indicator (P.hi w) q.1.2 * P.hi w q.1.1)) := by ring
      rw [hr]
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (norm_mul_le _ _).trans ?_
      calc ‖v q.2‖ * _ ≤ 1 * (3 * (p : ℝ)⁻¹ ^ prec n) := mul_le_mul (hv _) hn (norm_nonneg _) zero_le_one
        _ = 3 * (p : ℝ)⁻¹ ^ prec n := one_mul _
  have he := squeeze_zero_norm herr tendsto_one_div_add_atTop_nhds_zero_nat
  have := (hp1.sub hp2).add he
  rw [add_zero] at this
  exact this.congr fun n => by abel

theorem dirac_two_err (P : Par N) (F : Model 𝔈 K) (h : ℕ) {b : ℂ_[p] → ℂ_[p]} (hb : IsForm K b) {w : ℂ_[p]}
    (hw : ‖w‖ ≤ 1) (v : GL (Fin N) K → ℂ_[p]) (hv : ∀ x, ‖v x‖ ≤ 1) (e : ℕ)
    (d₁ d₂ : GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p]) (e₁ e₂ : GL (Fin N) K →₀ ℂ_[p]) :
    ‖(∑ t ∈ diracT P F h e d₁ d₂ e₁ e₂, b (diracC P F h e d₁ d₂ e₁ e₂ t) * (Polynomial.aeval w t.2 * v t.1)) -
      ((∑ q ∈ d₁.support ×ˢ e₁.support,
        b (d₁ q.1 * e₁ q.2) * ((v q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * P.hi w q.2)) -
      ∑ q ∈ d₂.support ×ˢ e₂.support,
        b (d₂ q.1 * e₂ q.2) * ((P.hi w q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * v q.2))‖ ≤
      ((∑ q ∈ d₁.support ×ˢ e₁.support, ‖d₁ q.1 * e₁ q.2‖) + ∑ q ∈ d₂.support ×ˢ e₂.support, ‖d₂ q.1 * e₂ q.2‖) *
        (3 * (p : ℝ)⁻¹ ^ e) := by
  have hcol : ∑ t ∈ diracT P F h e d₁ d₂ e₁ e₂, b (diracC P F h e d₁ d₂ e₁ e₂ t) * (Polynomial.aeval w t.2 * v t.1) =
      (∑ q ∈ d₁.support ×ˢ e₁.support, b (d₁ q.1 * e₁ q.2) *
        (Polynomial.aeval w (diracPoly P F h e (q.1.1, q.1.2, q.2)) * v q.1.1)) -
      ∑ q ∈ d₂.support ×ˢ e₂.support, b (d₂ q.1 * e₂ q.2) *
        (Polynomial.aeval w (diracPoly P F h e (q.2, q.1.2, q.1.1)) * v q.2) :=
    sum_diracT (M := ℂ_[p]) P F h e d₁ d₂ e₁ e₂
      (fun t => (AddMonoidHom.mulRight (Polynomial.aeval w t.2 * v t.1)).comp hb.toAddHom)
  rw [hcol]
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (norm_sum_le_of_le _ fun q _ => ?_) (norm_sum_le_of_le _ fun q _ => ?_)
  · have hn := diracPoly_near P F h e (q.1.1, q.1.2, q.2) hw
    have hr : b (d₁ q.1 * e₁ q.2) * (Polynomial.aeval w (diracPoly P F h e (q.1.1, q.1.2, q.2)) * v q.1.1) -
        b (d₁ q.1 * e₁ q.2) * ((v q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * P.hi w q.2) =
        b (d₁ q.1 * e₁ q.2) * (v q.1.1 * (Polynomial.aeval w (diracPoly P F h e (q.1.1, q.1.2, q.2)) -
          (nearCen N F h).indicator (P.hi w) q.1.2 * P.hi w q.2)) := by ring
    rw [hr]
    refine (norm_mul_le _ _).trans (mul_le_mul (hb.2.2.2 _) ?_ (norm_nonneg _) (norm_nonneg _))
    refine (norm_mul_le _ _).trans ?_
    calc ‖v q.1.1‖ * _ ≤ 1 * (3 * (p : ℝ)⁻¹ ^ e) := mul_le_mul (hv _) hn (norm_nonneg _) zero_le_one
      _ = 3 * (p : ℝ)⁻¹ ^ e := one_mul _
  · have hn := diracPoly_near P F h e (q.2, q.1.2, q.1.1) hw
    have hr : b (d₂ q.1 * e₂ q.2) * (Polynomial.aeval w (diracPoly P F h e (q.2, q.1.2, q.1.1)) * v q.2) -
        b (d₂ q.1 * e₂ q.2) * ((P.hi w q.1.1 * (nearCen N F h).indicator (P.hi w) q.1.2) * v q.2) =
        b (d₂ q.1 * e₂ q.2) * (v q.2 * (Polynomial.aeval w (diracPoly P F h e (q.2, q.1.2, q.1.1)) -
          (nearCen N F h).indicator (P.hi w) q.1.2 * P.hi w q.1.1)) := by ring
    rw [hr]
    refine (norm_mul_le _ _).trans (mul_le_mul (hb.2.2.2 _) ?_ (norm_nonneg _) (norm_nonneg _))
    refine (norm_mul_le _ _).trans ?_
    calc ‖v q.2‖ * _ ≤ 1 * (3 * (p : ℝ)⁻¹ ^ e) := mul_le_mul (hv _) hn (norm_nonneg _) zero_le_one
      _ = 3 * (p : ℝ)⁻¹ ^ e := one_mul _

theorem four_le (Xn Xm An Am Bn Bm : ℂ_[p]) {r₁ r₂ r₃ r₄ : ℝ} (h₁ : ‖Xn - (An - Bn)‖ ≤ r₁) (h₂ : ‖Xm - (Am - Bm)‖ ≤ r₂)
    (h₃ : ‖An - Am‖ ≤ r₃) (h₄ : ‖Bn - Bm‖ ≤ r₄) : ‖Xn - Xm‖ ≤ r₁ + r₂ + (r₃ + r₄) := by
  have e : Xn - Xm = (Xn - (An - Bn)) - (Xm - (Am - Bm)) + ((An - Am) - (Bn - Bm)) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    ((norm_sub_le _ _).trans (add_le_add h₃ h₄)))

theorem dirac_two (P : Par N) (F : Model 𝔈 K) (h : ℕ) (d₁ d₂ : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p]))
    (e₁ e₂ : ℕ → (GL (Fin N) K →₀ ℂ_[p])) (prec : ℕ → ℕ)
    (hprec : ∀ n, ((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, ‖d₁ n q.1 * e₁ n q.2‖) +
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, ‖d₂ n q.1 * e₂ n q.2‖) * (3 * (p : ℝ)⁻¹ ^ prec n) ≤ 1 / ((n : ℝ) + 1))
    {𝔅₁ : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p])} {𝔅₂ 𝔅₃ : Set (GL (Fin N) K → ℂ_[p])}
    (hL₁ : ∀ g ∈ 𝔅₁, ∀ k, g k ∈ CritCl.NormalClosureCoefficientField K) (hL₂ : ∀ g ∈ 𝔅₂, ∀ k, g k ∈ CritCl.NormalClosureCoefficientField K)
    (hL₃ : ∀ g ∈ 𝔅₃, ∀ k, g k ∈ CritCl.NormalClosureCoefficientField K) {c₀ c₀' : ℝ} (hc₀ : 0 ≤ c₀) (hc₀' : 0 ≤ c₀')
    (hU₁ : ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), Under {g | ∃ g₁ ∈ 𝔅₁, ∃ g₂ ∈ 𝔅₂,
      g = fun k : (GL (Fin N) K × GL (Fin N) K) × GL (Fin N) K => g₁ k.1 * g₂ k.2} c₀
      fun q => (P.coef f ω q.1.1 * (nearCen N F h).indicator (P.hi ω.w) q.1.2) * P.hi ω.w q.2)
    (hU₂ : ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), Under {g | ∃ g₁ ∈ 𝔅₁, ∃ g₂ ∈ 𝔅₃,
      g = fun k : (GL (Fin N) K × GL (Fin N) K) × GL (Fin N) K => g₁ k.1 * g₂ k.2} c₀'
      fun q => (P.hi ω.w q.1.1 * (nearCen N F h).indicator (P.hi ω.w) q.1.2) * P.coef f ω q.2)
    (hC₁ : ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ g₁ ∈ 𝔅₁, ∀ g₂ ∈ 𝔅₂,
      ‖(((d₁ n).sum fun k z => z * g₁ k) * (e₁ n).sum fun x z => z * g₂ x) -
        ((d₁ m).sum fun k z => z * g₁ k) * (e₁ m).sum fun x z => z * g₂ x‖ ≤ ε)
    (hC₂ : ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ g₁ ∈ 𝔅₁, ∀ g₂ ∈ 𝔅₃,
      ‖(((d₂ n).sum fun k z => z * g₁ k) * (e₂ n).sum fun x z => z * g₂ x) -
        ((d₂ m).sum fun k z => z * g₁ k) * (e₂ m).sum fun x z => z * g₂ x‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ b, IsForm K b → ∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N),
      ‖∑ t ∈ diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
          b (diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n) t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1) -
        ∑ t ∈ diracT P F h (prec m) (d₁ m) (d₂ m) (e₁ m) (e₂ m),
          b (diracC P F h (prec m) (d₁ m) (d₂ m) (e₁ m) (e₂ m) t) * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)‖ ≤ ε := by
  intro ε hε
  have hδ : 0 < ε / (4 * (c₀ + c₀' + 1)) := div_pos hε (by positivity)
  obtain ⟨n₁, h₁⟩ := hC₁ _ hδ
  obtain ⟨n₂, h₂⟩ := hC₂ _ hδ
  obtain ⟨n₃, h₃⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  refine ⟨max (max n₁ n₂) n₃, fun n hn m hm b hb f ω => ?_⟩
  have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn₂ : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn₃ : n₃ ≤ n := le_trans (le_max_right _ _) hn
  have hm₁ : n₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hm₂ : n₂ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have hm₃ : n₃ ≤ m := le_trans (le_max_right _ _) hm
  have small : ∀ k ≥ n₃, 1 / ((k : ℝ) + 1) ≤ ε / 4 := fun k hk =>
    le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)) h₃.le
  have hv : ∀ x, ‖P.coef f ω x‖ ≤ 1 := fun x => Overconvergence.norm_coef f ω
  have eN := (dirac_two_err P F h hb ω.le (P.coef f ω) hv (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n)).trans
    ((hprec n).trans (small n hn₃))
  have eM := (dirac_two_err P F h hb ω.le (P.coef f ω) hv (prec m) (d₁ m) (d₂ m) (e₁ m) (e₂ m)).trans
    ((hprec m).trans (small m hm₃))
  have y₁ := form_cauchy hb hL₁ hL₂ (hU₁ f ω) (d₁ n) (d₁ m) (e₁ n) (e₁ m) hδ.le
    (h₁ n hn₁ m hm₁)
  have y₂ := form_cauchy hb hL₁ hL₃ (hU₂ f ω) (d₂ n) (d₂ m) (e₂ n) (e₂ m) hδ.le
    (h₂ n hn₂ m hm₂)
  refine (four_le _ _ _ _ _ _ eN eM y₁ y₂).trans ?_
  have hcδ : (c₀ + c₀') * (ε / (4 * (c₀ + c₀' + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

theorem hi_eq_coef (P : Par N) (ω : AffinoidPoint K N) :
    P.hi ω.w = P.coef (BoundaryVector.tp K P) ⟨ω.w, 1, ω.le, (BoundaryVector.om (K := K) (N := N) 0).mem⟩ := by
  have hp : 2 < p := by have := (Fact.out : 7 ≤ p); omega
  let ω₀ : AffinoidPoint K N := ⟨ω.w, 1, ω.le, (BoundaryVector.om (K := K) (N := N) 0).mem⟩
  refine funext fun x => ?_
  unfold Par.hi Par.coef
  by_cases hx : idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N
  · congr 1
    rw [BoundaryVector.tp, Crit.of_top hp]
    have hw : (ω₀.mul (idOrInverseTranspose P.o x)).w = ω.w := by
      unfold AffinoidPoint.mul
      split_ifs with hh
      · exact hh.choose_spec.1
      · rfl
    have hy : (ω₀.mul (idOrInverseTranspose P.o x)).y = mats ↑(idOrInverseTranspose P.o x) := by
      unfold AffinoidPoint.mul
      split_ifs with hh
      · rw [hh.choose_spec.2]
        exact mul_one _
      · exfalso
        apply hh
        have h0 := BoundaryVector.om_mul_y_eq_mats (K := K) (N := N) (w := 0) hx
        refine ⟨⟨ω.w, ((BoundaryVector.om (K := K) (N := N) 0).mul (idOrInverseTranspose P.o x)).y, ω.le,
          ((BoundaryVector.om (K := K) (N := N) 0).mul (idOrInverseTranspose P.o x)).mem⟩, rfl, ?_⟩
        show ((BoundaryVector.om (K := K) (N := N) 0).mul (idOrInverseTranspose P.o x)).y = mats ↑(idOrInverseTranspose P.o x) * 1
        rw [h0, mul_one]
    rw [hw, hy]
  · simp [Par.cut, hx]

theorem hi_mem_coefs (P : Par N) (ω : AffinoidPoint K N) : P.hi ω.w ∈ P.coefs K := ⟨_, _, hi_eq_coef P ω⟩

theorem holds_holder (P : Par N) (F : Model 𝔈 K) {h a : ℕ} (H : P.Holds F h a) (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N)
    {φ ψ : GL (Fin N) K → NormalClosureIntegers K} (hφ : algebraMap _ ℂ_[p] ∘ φ = P.coef f ω) (hψ : algebraMap _ ℂ_[p] ∘ ψ = P.hi ω.w) :
    IsHolder F h a fun k : GL (Fin N) K × GL (Fin N) K => φ k.1 * (nearCen N F h).indicator ψ k.2 := by
  intro d e hd
  rw [Overconvergence.dvd_iff]
  refine (le_of_eq ?_).trans (H d e hd f ω)
  congr 1
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_intCast, map_mul]
  congr 2
  · exact congrFun hφ k.1
  · by_cases hk : k.2 ∈ nearCen N F h
    · simp only [Set.indicator, hk, if_true]
      exact congrFun hψ k.2
    · simp [Set.indicator, hk]

section One
variable {G Λ A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ]

theorem dirac_one (hι : IsPoint ι) (χ : Chars G ℂ_[p]) {M : ℝ} (hM : ∀ x : Iwasawa Λ G, ‖ev ι x χ‖ ≤ M) (P : Par N)
    (F : Model 𝔈 K) (h : ℕ) (φ : GL (Fin N) K → Iwasawa Λ G) (d₁ d₂ : ℕ → (GL (Fin N) K × GL (Fin N) K →₀ ℂ_[p]))
    (e₁ e₂ : ℕ → (GL (Fin N) K →₀ ℂ_[p])) (prec : ℕ → ℕ)
    (hprec : ∀ n, ((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, ‖d₁ n q.1 * e₁ n q.2‖) +
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, ‖d₂ n q.1 * e₂ n q.2‖) * ((p : ℝ)⁻¹ ^ prec n * ‖(1 : A)‖ * M) ≤
        1 / ((n : ℝ) + 1))
    {L₁ L₂ L₃ L₄ : A}
    (h1 : Tendsto (fun n => (d₁ n).sum fun k z =>
      z • ev ι (φ k.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) k.2) χ) atTop (𝓝 L₁))
    (h2 : Tendsto (fun n => (e₁ n).sum fun x z => z • ev ι (P.hiIn (Iwasawa Λ G) x) χ) atTop (𝓝 L₂))
    (h3 : Tendsto (fun n => (d₂ n).sum fun k z =>
      z • ev ι (P.hiIn (Iwasawa Λ G) k.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) k.2) χ) atTop (𝓝 L₃))
    (h4 : Tendsto (fun n => (e₂ n).sum fun x z => z • ev ι (φ x) χ) atTop (𝓝 L₄)) :
    Tendsto (fun n => ∑ t ∈ diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
      diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n) t • ev ι (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) t.2 * φ t.1) χ)
      atTop (𝓝 (L₁ * L₂ - L₃ * L₄)) := by
  have hm := (tendsto_prod_ev hι h1 h2).sub (tendsto_prod_ev hι h3 h4)
  have hcol : ∀ n, ∑ t ∈ diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
      diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n) t • ev ι (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) t.2 * φ t.1) χ =
      (∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, (d₁ n q.1 * e₁ n q.2) •
        ev ι (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (diracPoly P F h (prec n) (q.1.1, q.1.2, q.2)) * φ q.1.1) χ) -
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, (d₂ n q.1 * e₂ n q.2) •
        ev ι (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (diracPoly P F h (prec n) (q.2, q.1.2, q.1.1)) * φ q.2) χ :=
    fun n => sum_diracT (M := A) P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n)
      (fun t => (LinearMap.smulRight LinearMap.id
        (ev ι (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) t.2 * φ t.1) χ) : ℂ_[p] →ₗ[ℂ_[p]] A).toAddMonoidHom)
  have herr : ∀ n, ‖(∑ t ∈ diracT P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n),
      diracC P F h (prec n) (d₁ n) (d₂ n) (e₁ n) (e₂ n) t • ev ι (algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) t.2 * φ t.1) χ) -
      ((∑ q ∈ (d₁ n).support ×ˢ (e₁ n).support, (d₁ n q.1 * e₁ n q.2) •
        ev ι (φ q.1.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) q.1.2 * P.hiIn (Iwasawa Λ G) q.2) χ) -
      ∑ q ∈ (d₂ n).support ×ˢ (e₂ n).support, (d₂ n q.1 * e₂ n q.2) •
        ev ι (P.hiIn (Iwasawa Λ G) q.1.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) q.1.2 * φ q.2) χ)‖ ≤
      1 / ((n : ℝ) + 1) := by
    intro n
    rw [hcol n, sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (norm_sub_le _ _).trans (le_trans ?_ (hprec n))
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    refine add_le_add (norm_sum_le_of_le _ fun q _ => ?_) (norm_sum_le_of_le _ fun q _ => ?_)
    · rw [← smul_sub]
      refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← hι.evHom_apply, ← hι.evHom_apply, ← map_sub, hι.evHom_apply]
      apply ev_dvd_le hι χ hM
      have hd := diracPoly_dvd (R := Iwasawa Λ G) P F h (prec n) (q.1.1, q.1.2, q.2)
      have hr : algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (diracPoly P F h (prec n) (q.1.1, q.1.2, q.2)) * φ q.1.1 -
          φ q.1.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) q.1.2 * P.hiIn (Iwasawa Λ G) q.2 =
          -(((nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) q.1.2 * P.hiIn (Iwasawa Λ G) q.2 -
            algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (diracPoly P F h (prec n) (q.1.1, q.1.2, q.2))) * φ q.1.1) := by ring
      rw [hr]
      exact (dvd_neg).2 (dvd_mul_of_dvd_left hd _)
    · rw [← smul_sub]
      refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← hι.evHom_apply, ← hι.evHom_apply, ← map_sub, hι.evHom_apply]
      apply ev_dvd_le hι χ hM
      have hd := diracPoly_dvd (R := Iwasawa Λ G) P F h (prec n) (q.2, q.1.2, q.1.1)
      have hr : algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (diracPoly P F h (prec n) (q.2, q.1.2, q.1.1)) * φ q.2 -
          P.hiIn (Iwasawa Λ G) q.1.1 * (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) q.1.2 * φ q.2 =
          -(((nearCen N F h).indicator (P.hiIn (Iwasawa Λ G)) q.1.2 * P.hiIn (Iwasawa Λ G) q.1.1 -
            algebraMap (NormalClosureIntegers K)[X] (Iwasawa Λ G) (diracPoly P F h (prec n) (q.2, q.1.2, q.1.1))) * φ q.2) := by ring
      rw [hr]
      exact (dvd_neg).2 (dvd_mul_of_dvd_left hd _)
  have he := squeeze_zero_norm herr tendsto_one_div_add_atTop_nhds_zero_nat
  have := hm.add he
  rw [add_zero] at this
  exact this.congr fun n => by abel

end One

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
