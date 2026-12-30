import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section U2N
variable {K : Type} [NormedCommRing K]

def LegendreBezoutCubicCoeff (lam x : K) : K :=
  -((6 : ℕ) : K) * (lam ^ 2 - lam + 1) * x + (((4 : ℕ) : K) * lam ^ 3 - ((3 : ℕ) : K) * lam ^ 2 - ((3 : ℕ) : K) * lam + ((4 : ℕ) : K))

def LegendreBezoutDerivCoeff (lam x : K) : K :=
  ((2 : ℕ) : K) * (lam ^ 2 - lam + 1) * x ^ 2 - (((2 : ℕ) : K) * lam ^ 3 - lam ^ 2 - lam + ((2 : ℕ) : K)) * x + lam * (lam - 1) ^ 2

theorem legendre_bezout_identity (lam x : K) : LegendreBezoutCubicCoeff lam x * (x * (x - 1) * (x - lam)) +
    LegendreBezoutDerivCoeff lam x * (3 * x ^ 2 - 2 * (1 + lam) * x + lam) = lam ^ 2 * (lam - 1) ^ 2 := by
  simp only [LegendreBezoutCubicCoeff, LegendreBezoutDerivCoeff]
  push_cast
  ring

def ClosedUnitBallSubring₅ (hK : IsUltrametricDist K) (h1 : ‖(1 : K)‖ ≤ 1) : Subring K where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' {a b} ha hb := (norm_mul_le a b).trans (by
    have := mul_le_mul ha hb (norm_nonneg _) zero_le_one; simpa using this)
  one_mem' := h1
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem legendre_newton_step_bound (hK : IsUltrametricDist K) (h1 : ‖(1 : K)‖ ≤ 1) (lam iD i2 x y : K)
    (hl : ‖lam‖ ≤ 1) (hiD : ‖iD‖ ≤ 1) (hi2 : ‖i2‖ ≤ 1) (hD : lam ^ 2 * (lam - 1) ^ 2 * iD = 1) (h2 : 2 * i2 = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let F := y ^ 2 - x * (x - 1) * (x - lam)
    let dx := LegendreBezoutDerivCoeff lam x * F * iD
    let dy := -(LegendreBezoutCubicCoeff lam x * y * F * i2 * iD)
    ‖dx‖ ≤ ‖F‖ ∧ ‖dy‖ ≤ ‖F‖ ∧
      (y + dy) ^ 2 - (x + dx) * (x + dx - 1) * (x + dx - lam) =
        -(LegendreBezoutCubicCoeff lam x * F ^ 2 * iD) + dy ^ 2 - (3 * x - 1 - lam) * dx ^ 2 - dx ^ 3 := by
  intro F dx dy
  set Bl := ClosedUnitBallSubring₅ hK h1 with hBl
  have mem : ∀ {z : K}, ‖z‖ ≤ 1 → z ∈ Bl := fun h => h
  have nat : ∀ n : ℕ, ((n : ℕ) : K) ∈ Bl := fun n => natCast_mem Bl n
  have hu : LegendreBezoutCubicCoeff lam x ∈ Bl := by
    simp only [LegendreBezoutCubicCoeff]
    have hl' := mem hl; have hx' := mem hx
    exact Bl.add_mem (Bl.mul_mem (Bl.mul_mem (Bl.neg_mem (nat 6)) (Bl.add_mem (Bl.sub_mem (Bl.pow_mem hl' 2) hl') Bl.one_mem)) hx')
      (Bl.add_mem (Bl.sub_mem (Bl.sub_mem (Bl.mul_mem (nat 4) (Bl.pow_mem hl' 3)) (Bl.mul_mem (nat 3) (Bl.pow_mem hl' 2)))
        (Bl.mul_mem (nat 3) hl')) (nat 4))
  have hv : LegendreBezoutDerivCoeff lam x ∈ Bl := by
    simp only [LegendreBezoutDerivCoeff]
    have hl' := mem hl; have hx' := mem hx
    exact Bl.add_mem (Bl.sub_mem (Bl.mul_mem (Bl.mul_mem (nat 2) (Bl.add_mem (Bl.sub_mem (Bl.pow_mem hl' 2) hl') Bl.one_mem)) (Bl.pow_mem hx' 2))
      (Bl.mul_mem (Bl.add_mem (Bl.sub_mem (Bl.sub_mem (Bl.mul_mem (nat 2) (Bl.pow_mem hl' 3)) (Bl.pow_mem hl' 2)) hl') (nat 2)) hx'))
      (Bl.mul_mem hl' (Bl.pow_mem (Bl.sub_mem hl' Bl.one_mem) 2))
  have hu1 : ‖LegendreBezoutCubicCoeff lam x‖ ≤ 1 := hu
  have hv1 : ‖LegendreBezoutDerivCoeff lam x‖ ≤ 1 := hv
  refine ⟨?_, ?_, ?_⟩
  · calc ‖dx‖ ≤ ‖LegendreBezoutDerivCoeff lam x‖ * ‖F‖ * ‖iD‖ := by
          simp only [dx]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖F‖ * 1 := by gcongr
      _ = ‖F‖ := by ring
  · calc ‖dy‖ ≤ ‖LegendreBezoutCubicCoeff lam x‖ * ‖y‖ * ‖F‖ * ‖i2‖ * ‖iD‖ := by
          simp only [dy, norm_neg]
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact norm_mul_le _ _
      _ ≤ 1 * 1 * ‖F‖ * 1 * 1 := by gcongr
      _ = ‖F‖ := by ring
  · have hb := legendre_bezout_identity lam x
    simp only [dx, dy, F]
    linear_combination (-(y ^ 2 - x * (x - 1) * (x - lam))) * hD +
      (-(LegendreBezoutCubicCoeff lam x * y ^ 2 * (y ^ 2 - x * (x - 1) * (x - lam)) * iD)) * h2 - (y ^ 2 - x * (x - 1) * (x - lam)) * iD * hb
end U2N

section U2N2
variable {K : Type} [NormedCommRing K]

theorem legendre_newton_step_mem_subring (hU : IsUltrametricDist K) (h1 : ‖(1 : K)‖ ≤ 1) (T : Subring K) (lam iD i2 x y : K) (ε : ℝ)
    (hl : ‖lam‖ ≤ 1) (hiD : ‖iD‖ ≤ 1) (hi2 : ‖i2‖ ≤ 1) (hD : lam ^ 2 * (lam - 1) ^ 2 * iD = 1) (h2 : 2 * i2 = 1)
    (hlT : lam ∈ T) (hiDT : iD ∈ T) (hi2T : i2 ∈ T) (hxT : x ∈ T) (hyT : y ∈ T) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hε1 : ε ≤ 1) (hF : ‖y ^ 2 - x * (x - 1) * (x - lam)‖ ≤ ε) :
    let F := y ^ 2 - x * (x - 1) * (x - lam)
    let x' := x + LegendreBezoutDerivCoeff lam x * F * iD
    let y' := y + -(LegendreBezoutCubicCoeff lam x * y * F * i2 * iD)
    x' ∈ T ∧ y' ∈ T ∧ ‖x' - x‖ ≤ ε ∧ ‖y' - y‖ ≤ ε ∧ ‖x'‖ ≤ 1 ∧ ‖y'‖ ≤ 1 ∧
      ‖y' ^ 2 - x' * (x' - 1) * (x' - lam)‖ ≤ ε ^ 2 := by
  intro F x' y'
  obtain ⟨hdx, hdy, hid⟩ := legendre_newton_step_bound hU h1 lam iD i2 x y hl hiD hi2 hD h2 hx hy
  set Bl := ClosedUnitBallSubring₅ hU h1 with hBl
  have hmax : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => IsUltrametricDist.norm_add_le_max a b
  have hFT : F ∈ T := T.sub_mem (T.pow_mem hyT 2) (T.mul_mem (T.mul_mem hxT (T.sub_mem hxT T.one_mem)) (T.sub_mem hxT hlT))
  have huT : LegendreBezoutCubicCoeff lam x ∈ T := by
    simp only [LegendreBezoutCubicCoeff]
    exact T.add_mem (T.mul_mem (T.mul_mem (T.neg_mem (natCast_mem T 6)) (T.add_mem (T.sub_mem (T.pow_mem hlT 2) hlT) T.one_mem)) hxT)
      (T.add_mem (T.sub_mem (T.sub_mem (T.mul_mem (natCast_mem T 4) (T.pow_mem hlT 3)) (T.mul_mem (natCast_mem T 3) (T.pow_mem hlT 2)))
        (T.mul_mem (natCast_mem T 3) hlT)) (natCast_mem T 4))
  have hvT : LegendreBezoutDerivCoeff lam x ∈ T := by
    simp only [LegendreBezoutDerivCoeff]
    exact T.add_mem (T.sub_mem (T.mul_mem (T.mul_mem (natCast_mem T 2) (T.add_mem (T.sub_mem (T.pow_mem hlT 2) hlT) T.one_mem)) (T.pow_mem hxT 2))
      (T.mul_mem (T.add_mem (T.sub_mem (T.sub_mem (T.mul_mem (natCast_mem T 2) (T.pow_mem hlT 3)) (T.pow_mem hlT 2)) hlT) (natCast_mem T 2)) hxT))
      (T.mul_mem hlT (T.pow_mem (T.sub_mem hlT T.one_mem) 2))
  have hdx' : ‖x' - x‖ ≤ ε := by simp only [x', add_sub_cancel_left]; exact hdx.trans hF
  have hdy' : ‖y' - y‖ ≤ ε := by simp only [y', add_sub_cancel_left]; exact hdy.trans hF
  refine ⟨T.add_mem hxT (T.mul_mem (T.mul_mem hvT hFT) hiDT),
    T.add_mem hyT (T.neg_mem (T.mul_mem (T.mul_mem (T.mul_mem (T.mul_mem huT hyT) hFT) hi2T) hiDT)), hdx', hdy', ?_, ?_, ?_⟩
  · have : x' = x + (x' - x) := by ring
    rw [this]; exact (hmax _ _).trans (max_le hx (hdx'.trans hε1))
  · have : y' = y + (y' - y) := by ring
    rw [this]; exact (hmax _ _).trans (max_le hy (hdy'.trans hε1))
  · have hid' : y' ^ 2 - x' * (x' - 1) * (x' - lam) = -(LegendreBezoutCubicCoeff lam x * F ^ 2 * iD) +
        (-(LegendreBezoutCubicCoeff lam x * y * F * i2 * iD)) ^ 2 - (3 * x - 1 - lam) * (LegendreBezoutDerivCoeff lam x * F * iD) ^ 2 -
        (LegendreBezoutDerivCoeff lam x * F * iD) ^ 3 := hid
    rw [hid']
    have hu1 : ‖LegendreBezoutCubicCoeff lam x‖ ≤ 1 := by
      have : LegendreBezoutCubicCoeff lam x ∈ Bl := by
        simp only [LegendreBezoutCubicCoeff]
        have hl' : lam ∈ Bl := hl
        have hx' : x ∈ Bl := hx
        exact Bl.add_mem (Bl.mul_mem (Bl.mul_mem (Bl.neg_mem (natCast_mem Bl 6)) (Bl.add_mem (Bl.sub_mem (Bl.pow_mem hl' 2) hl') Bl.one_mem)) hx')
          (Bl.add_mem (Bl.sub_mem (Bl.sub_mem (Bl.mul_mem (natCast_mem Bl 4) (Bl.pow_mem hl' 3)) (Bl.mul_mem (natCast_mem Bl 3) (Bl.pow_mem hl' 2)))
            (Bl.mul_mem (natCast_mem Bl 3) hl')) (natCast_mem Bl 4))
      exact this
    have h3 : ‖3 * x - 1 - lam‖ ≤ 1 := by
      have : 3 * x - 1 - lam ∈ Bl := by
        have e : (3 : K) = ((3 : ℕ) : K) := by norm_num
        rw [e]
        exact Bl.sub_mem (Bl.sub_mem (Bl.mul_mem (natCast_mem Bl 3) (show x ∈ Bl from hx)) Bl.one_mem) (show lam ∈ Bl from hl)
      exact this
    have hFn : ‖F‖ ≤ ε := hF
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hF
    have hsq : ∀ a : K, ‖a‖ ≤ ε → ‖a ^ 2‖ ≤ ε ^ 2 := fun a ha =>
      (norm_pow_le' a two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    have t1 : ‖-(LegendreBezoutCubicCoeff lam x * F ^ 2 * iD)‖ ≤ ε ^ 2 := by
      rw [norm_neg]
      calc ‖LegendreBezoutCubicCoeff lam x * F ^ 2 * iD‖ ≤ ‖LegendreBezoutCubicCoeff lam x‖ * ‖F ^ 2‖ * ‖iD‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ε ^ 2 * 1 := by gcongr; exact hsq F hFn
        _ = ε ^ 2 := by ring
    have t2 : ‖(-(LegendreBezoutCubicCoeff lam x * y * F * i2 * iD)) ^ 2‖ ≤ ε ^ 2 := hsq _ (hdy.trans hF)
    have t3 : ‖(3 * x - 1 - lam) * (LegendreBezoutDerivCoeff lam x * F * iD) ^ 2‖ ≤ ε ^ 2 :=
      (norm_mul_le _ _).trans (by
        calc ‖3 * x - 1 - lam‖ * ‖(LegendreBezoutDerivCoeff lam x * F * iD) ^ 2‖ ≤ 1 * ε ^ 2 := by
              gcongr; exact hsq _ (hdx.trans hF)
          _ = ε ^ 2 := one_mul _)
    have t4 : ‖(LegendreBezoutDerivCoeff lam x * F * iD) ^ 3‖ ≤ ε ^ 2 := by
      calc ‖(LegendreBezoutDerivCoeff lam x * F * iD) ^ 3‖ ≤ ‖LegendreBezoutDerivCoeff lam x * F * iD‖ ^ 3 := norm_pow_le' _ (by norm_num)
        _ ≤ ε ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hdx.trans hF) 3
        _ ≤ ε ^ 2 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
    rw [sub_eq_add_neg, sub_eq_add_neg]
    refine (hmax _ _).trans (max_le ((hmax _ _).trans (max_le ((hmax _ _).trans (max_le t1 t2)) ?_)) ?_)
    · rw [norm_neg]; exact t3
    · rw [norm_neg]; exact t4
end U2N2

section U2N3
variable {K : Type} [NormedCommRing K]

theorem exists_legendre_solution_near_newton (hK : IsCompleteUltrametricRing K) (T : Subring K) (hT : IsClosed (T : Set K)) (lam iD i2 x₀ y₀ : K) (ρ₀ : ℝ)
    (hl : ‖lam‖ ≤ 1) (hiD : ‖iD‖ ≤ 1) (hi2 : ‖i2‖ ≤ 1) (hD : lam ^ 2 * (lam - 1) ^ 2 * iD = 1) (h2 : 2 * i2 = 1)
    (hlT : lam ∈ T) (hiDT : iD ∈ T) (hi2T : i2 ∈ T) (hx0T : x₀ ∈ T) (hy0T : y₀ ∈ T) (hx0 : ‖x₀‖ ≤ 1) (hy0 : ‖y₀‖ ≤ 1)
    (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ < 1) (hF : ‖y₀ ^ 2 - x₀ * (x₀ - 1) * (x₀ - lam)‖ ≤ ρ₀) :
    ∃ x' ∈ T, ∃ y' ∈ T, ‖x' - x₀‖ ≤ ρ₀ ∧ ‖y' - y₀‖ ≤ ρ₀ ∧ y' ^ 2 = x' * (x' - 1) * (x' - lam) := by
  have hU : IsUltrametricDist K := hK.1
  have hC : CompleteSpace K := hK.2.1
  have h1 : ‖(1 : K)‖ ≤ 1 := hK.2.2
  let Fn : K × K → K := fun p => p.2 ^ 2 - p.1 * (p.1 - 1) * (p.1 - lam)
  let st : K × K → K × K := fun p =>
    (p.1 + LegendreBezoutDerivCoeff lam p.1 * Fn p * iD, p.2 + -(LegendreBezoutCubicCoeff lam p.1 * p.2 * Fn p * i2 * iD))
  let sq : ℕ → K × K := fun n => st^[n] (x₀, y₀)
  have hsq : ∀ n, sq (n + 1) = st (sq n) := fun n => Function.iterate_succ_apply' st n (x₀, y₀)
  have hmax : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => IsUltrametricDist.norm_add_le_max a b
  have hpow1 : ∀ n : ℕ, ρ₀ ^ (n + 1) ≤ 1 := fun n => pow_le_one₀ hρ0 hρ1.le
  have inv : ∀ n, (sq n).1 ∈ T ∧ (sq n).2 ∈ T ∧ ‖(sq n).1‖ ≤ 1 ∧ ‖(sq n).2‖ ≤ 1 ∧ ‖Fn (sq n)‖ ≤ ρ₀ ^ (n + 1) ∧
      ‖(sq n).1 - x₀‖ ≤ ρ₀ ∧ ‖(sq n).2 - y₀‖ ≤ ρ₀ := by
    intro n
    induction n with
    | zero => exact ⟨hx0T, hy0T, hx0, hy0, by simpa [sq, Fn] using hF, by simp [sq, hρ0], by simp [sq, hρ0]⟩
    | succ n ih =>
      obtain ⟨h1T, h2T, hn1, hn2, hFn, hd1, hd2⟩ := ih
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := legendre_newton_step_mem_subring hU h1 T lam iD i2 (sq n).1 (sq n).2 (ρ₀ ^ (n + 1)) hl hiD hi2 hD h2
        hlT hiDT hi2T h1T h2T hn1 hn2 (hpow1 n) hFn
      rw [hsq]
      refine ⟨a1, a2, a5, a6, a7.trans ?_, ?_, ?_⟩
      · rw [← pow_mul]; exact pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
      · have e : (st (sq n)).1 - x₀ = ((st (sq n)).1 - (sq n).1) + ((sq n).1 - x₀) := by ring
        rw [e]; exact (hmax _ _).trans (max_le (a3.trans (pow_le_of_le_one hρ0 hρ1.le (by omega))) hd1)
      · have e : (st (sq n)).2 - y₀ = ((st (sq n)).2 - (sq n).2) + ((sq n).2 - y₀) := by ring
        rw [e]; exact (hmax _ _).trans (max_le (a4.trans (pow_le_of_le_one hρ0 hρ1.le (by omega))) hd2)
  have hstep : ∀ n, ‖(sq (n + 1)).1 - (sq n).1‖ ≤ ρ₀ ^ (n + 1) ∧ ‖(sq (n + 1)).2 - (sq n).2‖ ≤ ρ₀ ^ (n + 1) := by
    intro n
    obtain ⟨h1T, h2T, hn1, hn2, hFn, -, -⟩ := inv n
    obtain ⟨-, -, a3, a4, -⟩ := legendre_newton_step_mem_subring hU h1 T lam iD i2 (sq n).1 (sq n).2 (ρ₀ ^ (n + 1)) hl hiD hi2 hD h2
        hlT hiDT hi2T h1T h2T hn1 hn2 (hpow1 n) hFn
    rw [hsq]; exact ⟨a3, a4⟩
  have hc1 : CauchySeq fun n => (sq n).1 := cauchySeq_of_le_geometric ρ₀ ρ₀ hρ1 fun n => by
    rw [dist_eq_norm, norm_sub_rev, ← pow_succ']; exact (hstep n).1
  have hc2 : CauchySeq fun n => (sq n).2 := cauchySeq_of_le_geometric ρ₀ ρ₀ hρ1 fun n => by
    rw [dist_eq_norm, norm_sub_rev, ← pow_succ']; exact (hstep n).2
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete hc1
  obtain ⟨y', hy'⟩ := cauchySeq_tendsto_of_complete hc2
  have hxT : x' ∈ T := hT.mem_of_tendsto hx' (Eventually.of_forall fun n => (inv n).1)
  have hyT : y' ∈ T := hT.mem_of_tendsto hy' (Eventually.of_forall fun n => (inv n).2.1)
  refine ⟨x', hxT, y', hyT, ?_, ?_, ?_⟩
  · exact le_of_tendsto ((continuous_norm.comp (continuous_sub_right x₀)).continuousAt.tendsto.comp hx')
      (Eventually.of_forall fun n => (inv n).2.2.2.2.2.1)
  · exact le_of_tendsto ((continuous_norm.comp (continuous_sub_right y₀)).continuousAt.tendsto.comp hy')
      (Eventually.of_forall fun n => (inv n).2.2.2.2.2.2)
  · have hG : Continuous fun p : K × K => p.2 ^ 2 - p.1 * (p.1 - 1) * (p.1 - lam) := by fun_prop
    have ht := (hG.tendsto (x', y')).comp (hx'.prodMk_nhds hy')
    have h0 : Tendsto (fun n => Fn (sq n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (inv n).2.2.2.2.1) ?_
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul ρ₀
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      ring
    have := tendsto_nhds_unique ht h0
    exact sub_eq_zero.1 this
end U2N3

end PadicSections.G.LocalCurveModels
