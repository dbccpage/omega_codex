import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.Reduction
namespace ArtinSoluble.X.Fr.Pos
open Filter Topology ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGaloisProofs.a12_as
open scoped ComplexOrder ComplexConjugate

theorem open_half (r : ℝ) : IsOpen {u : ℂ | r < u.re} := isOpen_lt continuous_const Complex.continuous_re

theorem ident {f g : ℂ → ℂ} {r s x : ℝ} (a : AnalyticOnNhd ℂ f {u | r < u.re}) (b : DifferentiableOn ℂ g {u | s < u.re})
    (e : ∀ u : ℂ, x < u.re → f u = g u) {z : ℂ} (hr : r < z.re) (hs : s < z.re) : f =ᶠ[𝓝 z] g := by
  obtain ⟨y, l, m⟩ := ((eventually_gt_atTop (max r s)).and (eventually_gt_atTop x)).exists
  exact eventuallyEq_of_mem ((open_half _).mem_nhds (max_lt hr hs)) (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (a.mono fun _ h => (max_lt_iff.1 h.out).1) ((b.analyticOnNhd (open_half _)).mono fun _ h => (max_lt_iff.1 h.out).2)
    (convex_halfSpace_re_gt _).isPreconnected (z₀ := y) l (eventuallyEq_of_mem ((open_half x).mem_nhds m) e))

variable {B : Base} (ax : B.toPlaces.HasBoundedNormMultiplicity) {a : B.P → ℂ}

theorem asaiSeries_nonneg (h : st a = a) (c) (u : ℝ) : 0 ≤ Apm c (sh a u) := by
  have e (p) : sh a u (bar p) = conj (sh a u p) := by
    simp only [sh, placeNorm_bar₂, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [← congrFun h p]; simp [st]
  generalize sh a u = b at e
  have m (p) : conj (mu p) * conj (b p) = mu p * b p := by
    unfold mu; split_ifs with k
    exacts [by rw [← e, show bar p = p from dif_neg k.1, map_one], by simp]
  have (z : ℂ) (h : conj z = z) : 0 ≤ z.exp := by obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 h; exact_mod_cast r.exp_nonneg
  exact this _ (by simp [pr, Complex.conj_tsum, e, m, Complex.mul_conj, map_ofNat])

include ax
theorem sh_sh (u v : ℂ) : sh (sh a u) v = sh a (u + v) := funext fun p => by
  simp only [sh, neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (placeNorm_pos₃ ax p).ne'), mul_assoc]

theorem asaiSeries_neg_mul_pos (u : ℂ) : Apm (-1) (sh a u) * Apm 1 (sh a u) = D (sh a (2 * u)) a := by
  rw [Apm, Apm, D, ← Complex.exp_add, two_mul, ← sh_sh ax,
    show pr (sh (sh a u) u) a = pr (sh a u) (sh a u) from tsum_congr fun p => by simp only [sh, placeNorm_bar₂]; ring]
  congr 1; push_cast; ring

variable (sum : ∀ s : ℝ, 1 / 2 < s → Summable fun p : B.P => ‖(mu p : ℂ)‖ * (nm p : ℝ) ^ (-s)) {K : ℝ}
  (bd : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-(1 / 2) : ℝ))
include sum bd

theorem diff (c) : DifferentiableOn ℂ (fun u => Apm c (sh a u)) {u | 0 < u.re} := fun z (h : 0 < z.re) => by
  have := (differentiableOn_asai_shift ax sum (sh a (z / 2 - 1 / 2)) K _ (half_pos h) (fun p =>
    (norm_mul_le_of_le (bd p) (Complex.norm_natCast_cpow_of_pos (placeNorm_pos₃ ax p) _).le).trans_eq (by
      rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.2 (placeNorm_pos₃ ax p))]; congr 2; simp; ring)) c).differentiableAt
    ((open_half _).mem_nhds (x := z - (z / 2 - 1 / 2)) (by simp; linarith))
  simpa only [Function.comp_def, sh_sh ax, add_sub_cancel, id] using (this.comp z (differentiableAt_id.sub_const _)).differentiableWithinAt

variable {F : ℤˣ → ℂ → ℂ} {r : ℝ} (neg : r < 0)
  (hF : ∀ c, AnalyticOnNhd ℂ (F c) {u | r < u.re} ∧ ∀ u : ℂ, 1 / 2 < u.re → F c u = u * Apm c (sh a u)) {g : ℂ → ℂ} (d : Differentiable ℂ g)
include neg hF d

theorem eq_zero (z : g 1 = 0) {S c} {x θ : ℝ} {E : ℂ → ℂ} (dE : DifferentiableOn ℂ E {u | -θ < u.re}) (pos : 0 < θ)
    (e : ∀ u : ℂ, 1 < u.re → x < u.re → g (1 + 2 * u) * E u = 2 * u * Apm c (sh (off S a) u)) : F c 0 = 0 := by
  refine (ident (x := max 1 x) (s := max (-θ) (-(1 / 2))) (hF c).1 ((by fun_prop : Differentiable ℂ fun u => g (1 + 2 * u) / 2).differentiableOn.mul
    ((dE.mono fun _ h => (max_lt_iff.1 h.out).1).mul ((exS_diff ax S c a K _ bd).cexp.mono fun _ h => (max_lt_iff.1 h.out).2)))
    (fun u h => ?_) (z := 0) neg (by simp [pos])).eq_of_nhds.trans (by simp [z])
  obtain ⟨h, k⟩ := max_lt_iff.1 h
  obtain ⟨s, t⟩ := summable_asai_series ax sum a K _ one_half_pos bd u (by linarith)
  rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, div_mul_eq_mul_div, e u h k, (hF c).2 u (by linarith), asai_eq_off_mul_exp S c a u s t]; ring

theorem deriv_pos (sd : st a = a) (ne : g 1 ≠ 0) (e : ∀ u : ℂ, 0 < u.re → g (u + 1) = u * D (sh a u) (st a)) (z : F (-1) 0 = 0) :
    ∃ x : ℝ, 0 < x ∧ F (-1) 0 = 0 ∧ deriv (F (-1)) 0 = x := by
  suffices h : 0 < deriv (F (-1)) 0 from ⟨_, h.1, z, Complex.ext rfl h.2.symm⟩
  have D (c) := ((hF c).1 0 neg).differentiableAt
  refine lt_of_le_of_ne' ?_ fun q => ?_
  · refine ge_of_tendsto ((D (-1)).hasDerivAt.comp_ofReal (z := 0)).tendsto_slope_zero_right (eventually_nhdsWithin_of_forall fun t (h : 0 < t) => ?_)
    rw [zero_add, (ident (hF _).1 (differentiableOn_id.mul (diff ax sum bd (-1))) (hF _).2 (z := t) (neg.trans h) h).eq_of_nhds]
    simpa [z, h.ne'] using asaiSeries_nonneg sd _ t
  have := (ident (x := 1 / 2) (g := fun u => u * (g (2 * u + 1) / 2)) ((hF (-1)).1.mul (hF 1).1) (Differentiable.differentiableOn (by fun_prop))
    (fun u h => by rw [(hF _).2 u h, (hF _).2 u h, e _ (by simp; linarith), sd, ← asaiSeries_neg_mul_pos ax]; ring) (z := 0) neg neg).deriv_eq
  rw [deriv_fun_mul (D _) (D _), deriv_fun_mul (by fun_prop) (by fun_prop), q, z] at this
  simpa [ne] using this.symm

end ArtinSoluble.X.Fr.Pos
