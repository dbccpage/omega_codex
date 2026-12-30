import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main

namespace FormsAsCovers.Infinity.True.Base

open Grand.Limit hiding Tame
open Filter Topology Polar
open FormsAsCovers.Infinity.Unit (slideMap periodMap FlatJet square jet_add jet_const_mul)
open FormsAsCovers.Infinity.Norm (Fibre Size by₁ Fn derivLinearMap)
open Near.Arch (reDet imDet)
open scoped RealInnerProductSpace ComplexConjugate

variable {n : ℕ} {x : Point n} {P : Type} {Y : Tests.Space P}

noncomputable def root (x : Point n) : ℝ := (‖detAt x * yAt x‖.log / 8).exp

theorem phase_invariant_y : IsUnitScalingInvariant fun x : Point n => ‖yAt x‖ := fun c d e y => by
  simp only [← yAt_eq_inv, rescale, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, norm_smul, mul_comm d c, e, one_mul]

theorem phase_invariant_root : IsUnitScalingInvariant (root (n := n)) := fun c d e y => by
  simp only [root, norm_mul, show ‖yAt (rescale c d y)‖ = _ from phase_invariant_y c d e y]; rfl

theorem root_eq : root = fun x : Point n => ((‖detAt x * yAt x‖ ^ 2).log / 16).exp := by ext; rw [root, Real.log_pow]; congr 1; push_cast; ring

theorem contDiffAt_root (ne : detAt x ≠ 0) (y : yAt x ≠ 0) : ContDiffAt ℝ 2 root x := by
  have det {A : Point n → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, ContDiff ℝ 2 (A · i j)) : ContDiff ℝ 2 fun x => (A x).det := by
    simp only [Matrix.det_apply']; exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => h ..)
  have d : ContDiffAt ℝ 2 detAt x := (det fun _ _ => by simp only [Matrix.of_apply]; fun_prop).contDiffAt
  have adj (i j) : ContDiff ℝ 2 fun x : Point n => (Matrix.of x.1).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    exact det fun _ _ => by simp only [Matrix.updateRow_apply, Matrix.of_apply]; split_ifs <;> fun_prop
  have top : ContDiff ℝ 2 fun x : Point n => ∑ i, x.2.2 i * ∑ j, (Matrix.of x.1).adjugate i j * x.2.1 j :=
    .sum fun i _ => .mul (by fun_prop) (.sum fun j _ => (adj i j).mul (by fun_prop))
  have s : ContDiffAt ℝ 2 yAt x := top.contDiffAt.mul (d.inv ne)
  exact root_eq ▸ ((((d.mul s).norm_sq ℝ).log (by simp [ne, y])).div_const 16).exp

theorem fderiv_root (ne : detAt x ≠ 0) (z : yAt x ≠ 0) (a b : Vec n × Vec n) :
    fderiv ℝ root x (periodMap n a + slideMap x b) = ((root x / 8 : ℝ) / yAt x * slopeY x ⬝ᵥ Sum.elim a.1 a.2).re := by
  obtain ⟨d, y⟩ := deriv_det_y ne a b
  have h := ((contDiffAt_root ne z).differentiableAt two_ne_zero).hasFDerivAt.hasLineDerivAt (periodMap n a + slideMap x b)
  have inner (u v : ℂ) : ⟪u, u * v⟫ = ‖u‖ ^ 2 * v.re := by simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have m := (HasDerivAt.fun_mul d y).congr_deriv (g' := detAt x * yAt x * (slopeY x ⬝ᵥ Sum.elim a.1 a.2 / yAt x))
    (by simp only [zero_smul, add_zero]; field_simp; ring)
  rw [root_eq] at h ⊢
  rw [h.unique (((m.norm_sq.log (by simp [ne, z])).div_const 16).exp), div_mul_eq_mul_div _ (yAt x), mul_div_assoc _ _ (yAt x), Complex.re_ofReal_mul]
  simp only [zero_smul, add_zero, inner]
  have : ‖detAt x * yAt x‖ ≠ 0 := by simp [ne, z]
  generalize (slopeY x ⬝ᵥ Sum.elim a.1 a.2 / yAt x).re = r
  field_simp; ring

theorem flat_squares {k l : Point n →L[ℝ] ℝ} {c d : ℂ} {r : ℝ} (e : r * ‖c‖ ^ 2 = ‖d‖ ^ 2) (real : (c * yAt x).im = 0)
    (h : ∀ a b, k (periodMap n a + slideMap x b) = (c * slopeY x ⬝ᵥ Sum.elim a.1 a.2).re ∧ l (periodMap n a + slideMap x b) = (d * slopeY x ⬝ᵥ Sum.elim b.1 b.2).re) :
    FlatJet x (r • (2 : ℝ) • square k + (-1 : ℝ) • (2 : ℝ) • square l) := by
  have lin (a : Vec n × Vec n) : slopeY x ⬝ᵥ Sum.elim (Complex.I • a).1 (Complex.I • a).2 = .I * slopeY x ⬝ᵥ Sum.elim a.1 a.2 := by simp [slopeY, mul_add]
  have zero : slopeY x ⬝ᵥ Sum.elim (0 : Vec n × Vec n).1 (0 : Vec n × Vec n).2 = 0 := by simp
  have p := (h · 0); have s := h 0
  simp only [map_zero, add_zero, zero_add, zero, mul_zero, Complex.zero_re] at p s
  have val (u v) : (r • (2 : ℝ) • square k + (-1 : ℝ) • (2 : ℝ) • square l).2 u v = r * (2 * (k u * k v)) + -1 * (2 * (l u * l v)) := rfl
  simp only [Complex.sq_norm, Complex.normSq_apply] at e
  have first (u) : (r • (2 : ℝ) • square k + (-1 : ℝ) • (2 : ℝ) • square l).1 u = 0 := by simp [square]
  refine ⟨fun _ _ => ?_, fun w => ?_, fun _ _ => ?_, fun _ _ _ _ => first _, fun a b z u => ?_⟩ <;>
    simp only [val, first, ← (slideMap x).map_smul, ← (periodMap n).map_smul, p, s, lin]
  · ring
  · generalize slopeY x ⬝ᵥ Sum.elim w.1 w.2 = u
    simp; linear_combination 2 * (u.re ^ 2 + u.im ^ 2) * e
  · ring
  have : slopeY x ⬝ᵥ Sum.elim (a • x.2.1) (b • x.2.2) = yAt x * (a + b) := by
    rw [slopeY, sumElim_dotProduct_sumElim, dotProduct_smul, dotProduct_smul, yAt_eq_inv', dotProduct_comm, yAt_eq_inv]; simp; ring
  rw [show Unit.spin a b x = periodMap n (a • x.2.1, b • x.2.2) from rfl, (p _).1, (p _).2, this, ← mul_assoc c, Complex.mul_re, z, real]; simp

theorem fderiv_part (ne : detAt x ≠ 0) {β : Fn n} (m : β ∈ ({reDet, imDet} : Set (Fn n))) :
    ∃ d : ℂ, ‖d‖ = ‖detAt x‖ ∧ ∀ a b, fderiv ℝ β.1 x (periodMap n a + slideMap x b) = (d * slopeY x ⬝ᵥ Sum.elim b.1 b.2).re := by
  have key (A : ℂ →L[ℝ] ℝ) (a b) : fderiv ℝ (A ∘ detAt) x (periodMap n a + slideMap x b) = A (detAt x * slopeY x ⬝ᵥ Sum.elim b.1 b.2) :=
    ((Norm.diff (A.contDiff.comp Newton.contDiff_detAt)).hasFDerivAt.hasLineDerivAt _).unique (A.hasFDerivAt.comp_hasDerivAt _ (deriv_det_y ne a b).1)
  obtain rfl | rfl := m
  exacts [⟨_, rfl, key Complex.reCLM⟩, ⟨-.I * detAt x, by simp, fun a b => (key Complex.imCLM a b).trans (by simp)⟩]

def BoundsRoot [Divisors P] (L : Labels n P) (y₀ : ℝ) (G : P → ℝ) : Prop := ∀ X₀, |X₀| ≤ 1 → ∃ v, IsConvex v ∧
  ∀ κ p x, L.At κ p x → detAt x ≠ 0 → |‖detAt x‖.log| ≤ 2 → ‖yAt x‖ ≤ y₀ → v p = G p - L.z p * (root x - X₀) ^ 2

theorem norm_le_of_log (ne : detAt x ≠ 0) (l : |‖detAt x‖.log| ≤ 2) {δ} (y : ‖yAt x‖ ≤ δ / Real.exp 2) : ‖detAt x * yAt x‖ ≤ δ := by
  grw [norm_mul, (Real.log_le_iff_le_exp (by positivity)).1 (le_of_abs_le l), y, mul_div_cancel₀ _ (by positivity)]

theorem abs_root_le (h : ‖detAt x * yAt x‖ ≤ 1) : |root x| ≤ 1 := by
  rw [root, Real.abs_exp, Real.exp_le_one_iff]; linarith [Real.log_nonpos (norm_nonneg _) h]

theorem eventually_narrow [Divisors P] [NeZero n] (L : Labels n P) : ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ H in large P, ∀ {G Z : P → ℝ}, BoundsRoot L y₀ G → IsConvex G →
    (IsConvex fun p => Z p - 64 * Real.exp 2 * G p) → ∀ {Y : Tests.Space P} (F : Fibre Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = L.z → F.H = H →
    ∀ {A : Norm.Atlas n F} {N κ}, L.IsAtlas A N κ y₀ → IsNarrow A Z := by
  obtain ⟨y₁, p₁, lifts⟩ := L.eventually_lifts
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  filter_upwards [Ioc_mem_nhdsGT p₁, Ioc_mem_nhdsGT p₂, Ioc_mem_nhdsGT (show 0 < 1 / Real.exp 2 by positivity)] with y₀ l₁ l₂ l₃
  filter_upwards [lifts, flat] with H lifts flat G Z bound cG cZ Y F hY ez eH A N κ atlas x mem near t pt ey β part ε pε
  obtain ⟨hp, hα, ne, small⟩ : x ∈ domain n y₀ := atlas.domain ▸ mem
  have y : yAt x ≠ 0 := norm_pos_iff.1 (ey ▸ pow_pos pt 8)
  have two := near.trans_lt one_lt_two
  rw [atlas.labels]
  refine Labels.Loc.cover hY (lifts F hY ez eH x hp ne (small.le.trans l₁.2)) hp hα ne (fun _ c d e y => by simp only [β.2.2 c d e y]) ?_
  obtain ⟨v, cv, ev⟩ := bound (root x) (abs_root_le (norm_le_of_log ne two.le (small.le.trans l₃.2)))
  have sq : L.Loc x fun p y => G p - L.z p * (root y - root x) ^ 2 := ⟨1, one_ne_zero, _, eventually_saturate (exists_uAt hp hα).choose_spec
    (inter_mem ((isOpen_domain y₀).mem_nhds ⟨hp, hα, ne, small⟩) ((continuous_det.continuousAt.norm.log (by positivity)).abs.eventually_le_const two)),
    fun _ => ⟨v, cv, fun p y ⟨_, a, _⟩ m => let ⟨c, d, e, m, l⟩ := m y rfl; ev _ p y a m.2.2.1 l ((phase_invariant_y c d e y).ge.trans m.2.2.2.le)⟩⟩
  obtain ⟨d, nd, ed⟩ := fderiv_part ne part
  obtain ⟨r, er⟩ : ∃ r, r = 64 * Real.exp (14 * (‖detAt x‖.log / 8)) * t ^ 14 := ⟨_, rfl⟩
  have s := contDiffAt_root ne y
  have sβ : ContDiffAt ℝ 2 β.1 x := β.2.1.contDiffAt.of_le (by norm_cast)
  have s₁ := (s.sub (contDiffAt_const (c := root x))).pow 2; have s₂ := (sβ.sub (contDiffAt_const (c := β.1 x))).pow 2
  have le : r ≤ 64 * Real.exp 2 * t ^ 14 := by rw [er]; gcongr; linarith [le_of_abs_le near]
  refine (((sq.mul (c := r) (by rw [er]; positivity)).add (flat x hp hα ne (small.le.trans l₂.2) 0 (fun y => r * (root y - root x) ^ 2 + -1 * (β.1 y - β.1 x) ^ 2)
    (weight_zero fun c d e y => by simp only [phase_invariant_root c d e y, β.2.2 c d e y]) ((contDiffAt_const.mul s₁).add (contDiffAt_const.mul s₂)) ?_ ε pε)).add
    (.of_convex ((cZ.const_mul (pow_pos pt 14).le).add (cG.const_mul (sub_nonneg.2 le))))).congr fun _ _ => by rw [ez, eH]; ring
  rw [jet_add (contDiffAt_const.mul s₁) (contDiffAt_const.mul s₂), jet_const_mul s₁, jet_const_mul s₂, jet_square s, jet_square sβ]
  refine flat_squares (c := (root x / 8 : ℝ) / yAt x) ?_ (by rw [div_mul_cancel₀ _ y]; rfl) fun a b => ⟨fderiv_root ne y a b, ed a b⟩
  have det : ‖d‖ = Real.exp (‖detAt x‖.log / 8) ^ 8 := by rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by simp), Real.exp_log (by positivity), nd]
  have : root x = Real.exp (‖detAt x‖.log / 8) * t := by
    rw [root, norm_mul, ey, Real.log_mul (by positivity) (by positivity), add_div, Real.exp_add, Real.log_pow]; simp [Real.exp_log pt]
  rw [norm_div, this, Complex.norm_of_nonneg (by positivity), ey, det, er, show Real.exp (14 * _) = _ from Real.exp_nat_mul _ 14]
  field_simp; norm_num

variable {F : Fibre Y} {A : Norm.Atlas n F} {Z : P → ℝ}

theorem _root_.FormsAsCovers.Infinity.True.IsNarrow.size (h : IsNarrow A Z) (above : F.H - Z ∈ Y.Convex) (mem : x ∈ A.Ω) (near : |‖detAt x‖.log| ≤ 1) {t : ℝ} (pt : 0 < t)
    (ey : ‖yAt x‖ = t ^ 8) (e) : Size (A.short x) 1 (by₁ (Thom.dyCovector e x) exteriorUnit) (12 * t ^ 7) := by
  have ne := (A.ne mem).2.2
  obtain ⟨N, o, s, cover, k⟩ := h x mem near t pt ey reDet (.inl rfl) (3 * t ^ 14) (by positivity)
  have short (b) : derivLinearMap x b ((2 * t ^ 7)⁻¹ • reDet) ∈ A.short x := ⟨b, _, ⟨N, o, s, cover, fun E m => (k E m).imp_right fun ⟨v, c, e⟩ =>
    ⟨_, Y.Convex.smul_mem (show 0 ≤ (4 * t ^ 14)⁻¹ by positivity) (add_mem c (Y.Convex.smul_mem (pow_pos pt 14).le above)), fun p y a b c => by simp [e p y a b c]; field_simp; ring⟩⟩, rfl⟩
  obtain ⟨a, b, -⟩ := Near.Arch.linear_det ne (f := reDet) 2⁻¹ 2⁻¹ (by ext y; simp only [Norm.cx, reDet, Complex.re_eq_add_conj]; ring)
  have key {s} {c : ℂ} (d : derivLinearMap x s reDet = c • Thom.dyCovector e x) (nc : ‖c‖ = 2⁻¹ * ‖detAt x‖) : Size (A.short x) 1 (by₁ (Thom.dyCovector e x) exteriorUnit) (12 * t ^ 7) := by
    have c0 : c ≠ 0 := norm_pos_iff.1 (by rw [nc]; positivity)
    have t0 : (t : ℂ) ≠ 0 := mod_cast pt.ne'
    have low : 3⁻¹ ≤ ‖detAt x‖ := le_trans (by grw [Real.exp_neg, Real.exp_one_lt_three]) ((Real.le_log_iff_exp_le (by positivity)).1 (abs_le.1 near).1)
    convert (Size.prod (k := 1) (2 * t ^ 7 / c) [_] rfl (List.forall_mem_singleton.2 (short s))).of_le (d := 12 * t ^ 7) ?_ using 1
    · rw [map_smul, d, ← Complex.coe_smul, smul_smul]
      simp only [List.foldr, by₁, map_smul, LinearMap.smul_apply, smul_smul]
      exact (one_smul ℂ _).symm.trans (congrArg (· • _) (by push_cast; field_simp))
    rw [norm_div, nc, div_le_iff₀ (by positivity)]; simp [abs_of_pos pt]; nlinarith [pow_pos pt 7]
  cases e
  exacts [key b (by simp), key a (by simp)]

end FormsAsCovers.Infinity.True.Base
