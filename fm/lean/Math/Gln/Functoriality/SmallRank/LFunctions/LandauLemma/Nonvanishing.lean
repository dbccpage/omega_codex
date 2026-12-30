import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.ExponentBound
open Filter Topology Complex ComplexConjugate
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL.LandauNonvanishing
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.FamiliesAndTraces AutomorphicComparison EulerProductAnalysis Ex
variable {K : TotallyRealSubfield} {a b : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S : Finset (Pl K)} {x₀ : ℝ}
def sq (a : TotallyRealFieldFinitePlace K → ℕ → ℂ) : TotallyRealFieldFinitePlace K → ℕ → ℂ := fun v k => ((‖a v k‖ ^ 2 : ℝ) : ℂ)
def bar (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (conj s))
theorem bar_diff {f : ℂ → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ (bar f) := fun _ =>
  differentiableAt_conj_conj_iff.2 (h _)
theorem ds {f : ℂ → ℂ} (h : Differentiable ℂ f) (c) : Differentiable ℂ (dslope f c) := differentiableOn_univ.1
  ((differentiableOn_dslope univ_mem).2 h.differentiableOn)
theorem sub_mul_dslope_of_eq_zero {f : ℂ → ℂ} {c : ℂ} (h : f c = 0) (s) : (s - c) * dslope f c s = f s := by
  simpa [h] using sub_smul_dslope f c s
theorem conj_pow (v : TotallyRealFieldFinitePlace K) (z : ℂ) : conj ((qv v : ℂ) ^ z) = (qv v : ℂ) ^ conj z := by
  rw [cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_ne_zero.symm)]; simp
theorem term_shift (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (s z : ℂ) :
    term c S (s + z) = term (fun v k => c v k * (qv v : ℂ) ^ (-(k * z))) S s := funext fun x => by
  simp only [term]
  rw [mul_assoc, ← cpow_add _ _ (residueCard_cast_ne_zero₇ _)]; push_cast; ring_nf
theorem term_bar (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (s : ℂ) (x) :
    conj (term c S (conj s) x) = term (fun v k => conj (c v k)) S s x := by
  simp [term, conj_pow]
theorem conj_eulerProduct (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) : bar (EulerProductFunction c S) = EulerProductFunction (fun v k => conj (c v k)) S := funext fun s => by
  rw [bar, EulerProductFunction, ← exp_conj, EulerProductFunction, ← funext (term_bar c s)]
  exact congrArg _ (tsum_star (f := term c S (conj s)))
theorem core (sa : ∀ s : ℂ, x₀ < s.re → Summable (term (sq a) S s)) (sb : ∀ s : ℂ, x₀ < s.re → Summable (term (sq b) S s))
    (sc : ∀ s : ℂ, x₀ < s.re → Summable (term (a * b) S s)) (t : ℝ) {D : ℂ → ℂ} {σ : ℝ}
    (dD : DifferentiableOn ℂ D {s | σ < s.re}) (h : ∀ s : ℂ, x₀ < s.re → D s = EulerProductFunction (sq a) S s * EulerProductFunction (sq b) S s *
      EulerProductFunction (a * b) S (s + t * I) * bar (fun s => EulerProductFunction (a * b) S (s + t * I)) s) (s : ℂ) (hs : σ < s.re) : D s ≠ 0 := by
  let b' : TotallyRealFieldFinitePlace K → ℕ → ℂ := fun v k => b v k * (qv v : ℂ) ^ (-(k * (t * I)))
  have e : ∀ s, term (a * b) S (s + t * I) = term (a * b') S s := fun s => by
    rw [term_shift]; congr 1; ext v k; simp [b', mul_assoc]
  have e' : (fun s => EulerProductFunction (a * b) S (s + t * I)) = EulerProductFunction (a * b') S := funext fun s => by rw [EulerProductFunction, e, EulerProductFunction]
  have n : sq b = sq b' := by
    ext v k; have := two_le_qv₂ v
    simp only [sq, b', norm_mul]; rw [norm_natCast_cpow_of_pos (by omega)]; simp
  have k : ∀ s x, term (sq (a + star b')) S s x = term (sq a) S s x + term (sq b') S s x + term (a * b') S s x +
      term (fun v k => conj ((a * b') v k)) S s x := fun s x => by
    simp only [term, sq, ← normSq_eq_norm_sq, ← mul_conj, Pi.add_apply, Pi.mul_apply, Pi.star_apply, star_def,
      map_add, map_mul, conj_conj]
    ring
  have s3 : ∀ s : ℂ, x₀ < s.re → Summable (term (a * b') S s) := fun s hs => e s ▸ sc _ (by simpa using hs)
  have s4 : ∀ s : ℂ, x₀ < s.re → Summable (term (fun v k => conj ((a * b') v k)) S s) := fun s hs =>
    funext (term_bar (a * b') s) ▸ (s3 (conj s) (by simpa using hs)).star
  rw [n] at sb h
  refine nz (c := fun v k => ‖(a + star b') v k‖ ^ 2) (S := S) (x₀ := x₀ + 1) (fun _ _ => sq_nonneg _) ?_ dD
    (fun s hs => ?_) s hs
  · have : x₀ < ((x₀ + 1 : ℝ) : ℂ).re := by simp
    exact ((((sa _ this).add (sb _ this)).add (s3 _ this)).add (s4 _ this)).congr fun x => (k _ x).symm
  · have : x₀ < s.re := by linarith
    rw [h s this, e', congrFun e' s, conj_eulerProduct]
    simp only [EulerProductFunction, ← exp_add]
    rw [← (sa _ this).tsum_add (sb _ this), ← ((sa _ this).add (sb _ this)).tsum_add (s3 _ this),
      ← (((sa _ this).add (sb _ this)).add (s3 _ this)).tsum_add (s4 _ this)]
    exact congrArg _ (tsum_congr fun x => (k _ x).symm)
structure Dg (a : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S : Finset (Pl K)) (x₀ : ℝ) (A : ℂ → ℂ) : Prop where
  d : Differentiable ℂ A
  z : A 0 = 0
  sm : ∀ s : ℂ, x₀ < s.re → Summable (term (sq a) S s)
  e : ∀ s : ℂ, x₀ < s.re → A s = (s - 1) * EulerProductFunction (sq a) S s
theorem ne1 {s : ℂ} (h : 1 < s.re) : s - 1 ≠ 0 := fun e => by
  have := congrArg re e; simp at this; linarith
variable {A B G Q : ℂ → ℂ} (x1 : 1 ≤ x₀) (hA : Dg a S x₀ A)
include x1 hA
theorem gt (hB : Dg b S x₀ B) (sc : ∀ s : ℂ, x₀ < s.re → Summable (term (a * b) S s))
    (dG : Differentiable ℂ G) (dQ : Differentiable ℂ Q) (Q0 : ∀ s : ℂ, 1 < s.re → Q s ≠ 0)
    (e : ∀ s : ℂ, x₀ < s.re → G s = Q s * EulerProductFunction (a * b) S s) {s : ℂ} (hs : 1 < s.re) : G s ≠ 0 := fun z => by
  have d : ∀ {F : ℂ → ℂ}, Differentiable ℂ F → Differentiable ℂ fun w => F (w + s.im * I) := fun h =>
    h.comp (differentiable_id.add_const _)
  have q : ∀ w : ℂ, 1 < w.re → Q (w + s.im * I) ≠ 0 := fun w hw => Q0 _ (by simpa using hw)
  have q' : ∀ w : ℂ, 1 < w.re → bar (fun w => Q (w + s.im * I)) w ≠ 0 := fun w hw =>
    (map_ne_zero _).2 (q _ (by simpa using hw))
  refine core hA.sm hB.sm sc s.im (σ := 1) (D := fun w => A w * B w * G (w + s.im * I) *
    bar (fun w => G (w + s.im * I)) w / ((w - 1) * (w - 1) * Q (w + s.im * I) * bar (fun w => Q (w + s.im * I)) w))
    ((((hA.d.fun_mul hB.d).fun_mul (d dG)).fun_mul (bar_diff (d dG))).differentiableOn.fun_div
      (((by fun_prop : Differentiable ℂ fun w : ℂ => (w - 1) * (w - 1)).fun_mul (d dQ)).fun_mul
        (bar_diff (d dQ))).differentiableOn fun w hw =>
      mul_ne_zero (mul_ne_zero (mul_ne_zero (ne1 hw) (ne1 hw)) (q w hw)) (q' w hw)) (fun w hw => ?_) s.re
      (by simpa using hs) (by simp [z])
  have h1 := x1.trans_lt hw
  have := ne1 h1
  have := q w h1
  have := q' w h1
  rw [hA.e w hw, hB.e w hw, e _ (by simpa using hw)]
  simp only [bar] at this ⊢
  rw [e _ (by simpa using hw), map_mul]
  field_simp
omit x1 in
theorem eq1 (hB : Dg b S x₀ B) (sc : ∀ s : ℂ, x₀ < s.re → Summable (term (a * b) S s))
    (dG : Differentiable ℂ G) (e : ∀ s : ℂ, x₀ < s.re → G s = EulerProductFunction (a * b) S s) (t : ℝ) : G (1 + t * I) ≠ 0 := fun z => by
  have d : Differentiable ℂ fun w => dslope G (1 + t * I) (w + t * I) := (ds dG _).comp (differentiable_id.add_const _)
  refine core hA.sm hB.sm sc t (σ := -1) (D := fun w => A w * B w * dslope G (1 + t * I) (w + t * I) *
    bar (fun w => dslope G (1 + t * I) (w + t * I)) w)
    (((hA.d.fun_mul hB.d).fun_mul d).fun_mul (bar_diff d)).differentiableOn (fun w hw => ?_) 0 (by simp)
    (by simp [hA.z])
  simp only [bar]
  rw [hA.e w hw, hB.e w hw, ← e _ (by simpa using hw), ← e _ (by simpa using hw), ← sub_mul_dslope_of_eq_zero z (w + _),
    ← sub_mul_dslope_of_eq_zero z (conj w + _)]
  simp only [map_mul, map_sub, map_add, conj_conj, map_one]
  ring
theorem eq2 (t : ℝ) : A (1 + t * I) ≠ 0 := fun z => by
  have e1 : sq (star a) = sq a := by ext; simp [sq]
  have e2 : a * star a = sq a := by ext; simp [sq, mul_conj, normSq_eq_norm_sq]
  have e3 : bar (EulerProductFunction (sq a) S) = EulerProductFunction (sq a) S := by rw [conj_eulerProduct]; simp only [sq, conj_ofReal]; rfl
  have z' : bar A (1 - t * I) = 0 := by simp [bar, z]
  let P : ℂ → ℂ := fun w => dslope A (1 + t * I) (w + t * I) * dslope (bar A) (1 - t * I) w
  have d : Differentiable ℂ P :=
    ((ds hA.d _).comp (differentiable_id.add_const _)).fun_mul (ds (bar_diff hA.d) _)
  have k : ∀ w : ℂ, x₀ < w.re → P w = EulerProductFunction (sq a) S w * EulerProductFunction (sq a) S (w + t * I) := fun w hw => by
    have n1 := ne1 (x1.trans_lt hw)
    have n2 := ne1 (s := w + t * I) (by simpa using x1.trans_lt hw)
    have h1 := (sub_mul_dslope_of_eq_zero z (w + t * I)).trans (hA.e _ (by simpa using hw))
    have h2 := sub_mul_dslope_of_eq_zero z' w
    rw [bar, hA.e _ (by simpa using hw), map_mul, map_sub, conj_conj, map_one] at h2
    rw [← congrFun e3 w, bar]
    refine mul_left_cancel₀ (mul_ne_zero n1 n2) ?_
    simp only [P]
    linear_combination (w - (1 - t * I)) * dslope (bar A) (1 - t * I) w * h1 +
      (w + t * I - 1) * EulerProductFunction (sq a) S (w + t * I) * h2
  refine core (b := star a) hA.sm (e1 ▸ hA.sm) (e2 ▸ hA.sm) t (σ := -1) (D := fun w => P w * bar P w)
    (d.fun_mul (bar_diff d)).differentiableOn (fun w hw => ?_) 0 (by simp) ?_
  · rw [e1, e2, k w hw, bar, k _ (by simpa using hw), map_mul, show conj (EulerProductFunction (sq a) S (conj w)) = _ from congrFun e3 w, bar]
    ring
  · have := sub_mul_dslope_of_eq_zero z' 0
    rw [show bar A 0 = 0 by simp [bar, hA.z], mul_eq_zero] at this
    rcases this with h | h
    · have := congrArg re h; simp at this
    · simp [P, h]
end AutomorphicRepresentationsGL.LandauNonvanishing
