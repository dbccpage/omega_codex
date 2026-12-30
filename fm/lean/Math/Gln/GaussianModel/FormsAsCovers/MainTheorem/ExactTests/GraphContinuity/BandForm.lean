import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.ContinuousForms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.ThomPolynomial
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.GreenForm

namespace FormsAsCovers.Summit.Exact.Steady
open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup Same Size Jet)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open Polar (move Within convex_divisor_aux_of_bounded)
open Capelli (Mat)
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole)

theorem abs_le_tail {c w : ℕ → ℝ} {a : ℝ} {i : ℕ} (sum : HasSum (fun j => c j * w j) a) (one : ∀ j, |w j| ≤ 1) (rapid : ∀ s : ℕ, Summable fun j : ℕ => |c j| * (j + 2) ^ s)
    (z : ∀ j < i, w j = 0) (s : ℕ) : |a| * (i + 2) ^ s ≤ ∑' j, |c (j + i)| * (↑(j + i) + 2) ^ s := by
  replace sum := (hasSum_nat_add_iff' i).2 sum
  rw [sum_eq_zero fun j m => by rw [z j (mem_range.1 m), mul_zero], sub_zero] at sum
  have p : 0 < (i + 2 : ℝ) ^ s := by positivity
  refine le_of_eq_of_le (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos p]) ((sum.mul_right ((i + 2 : ℝ) ^ s)).norm_le_of_bounded
    ((summable_nat_add_iff (f := fun j : ℕ => |c j| * (j + 2) ^ s) i).2 (rapid s)).hasSum fun j => ?_)
  grw [Real.norm_eq_abs, abs_mul, abs_mul, one, mul_one, abs_of_pos p]; gcongr; omega

variable {P : Type} [Divisors P] {m q b C : ℕ} {F : Setup (whole P)} {Z H : (whole P).Convex} {A : Norm.Atlas (m + 2) F.toFibre} {τ V W : P → ℝ} {y₀ η ε : ℝ}
  {f : Mat (m + 2) → ℂ} {ω : Point (m + 2) → Jet (m + 2)} {π : Patches P}
  (slender : IsSlender A.At F.z τ V W y₀ η) (fit : True.Fit A y₀) (one : y₀ ≤ 1) (shape : IsShape y₀ A f ω b) (rapid : Rapid q F π)
  (fixed : ∀ {x y}, Same A.Γ x y → f y.1 = f x.1)
  (covers : ∀ x ∈ A.points V, ∃ h : ℕ → Mat _ → ℝ, HasSum (fun i => π.c i * h i x.1) (f x.1).re ∧ ∀ i, Covers A V W π C x i (h i))
include slender fit one shape

theorem exists_piece (k : ℕ) (pε : 0 < ε) : ∃ w, A.Piece (m + 1) w ∧ ∀ {l U x}, l < k → Level F W l U → (∀ᶠ p in U, 0 < V p) → x ∈ A.Ω → A.Converges U x →
    A.JetLE x (m + 1) (ω x - Norm.jet w x) ε := by
  obtain ⟨a, low⟩ := (slender.exists_low fit one).exists
  obtain ⟨w, piece, close⟩ := shape.limit (Z := V ⊓ ((k + 1 : ℝ) • F.z - W)) (L := (↑(k + 1) + 2) ^ a) (one_le_pow₀ (by linarith [(k + 1).cast_nonneg (α := ℝ)])) (fun x i => by
    obtain ⟨U, conv, on⟩ := exists_converges i
    obtain ⟨l, -, lt, level⟩ := exists_level (F := F) (W := W) (l := 0) (L := k + 1) (on.mono fun p q =>
      ⟨by simpa using (lt_min_iff.1 q).1.trans_le (slender.le p), by simpa using (lt_min_iff.1 q).2.le⟩)
    obtain ⟨t, beside, -, small, low⟩ := low conv i.1 level (on.mono fun p q => (lt_min_iff.1 q).1)
    exact ⟨⟨t, beside⟩, small, low.trans' (by gcongr)⟩) _ pε
  exact ⟨w, piece, fun lt level on i conv => close _ (conv.mem_points i ((on.and (level.pos.and level)).mono fun p h => lt_min h.1
    (sub_pos.2 (h.2.2.2.trans_lt (mul_lt_mul_of_pos_right (by gcongr) h.2.1)))))⟩

include rapid fixed covers

set_option maxHeartbeats 400000 in
theorem exists_value (pε : 0 < ε) : ∃ I : ℕ, ∀ᶠ l in atTop, ∀ {U : Ultrafilter P} {x θ}, A.Converges U x → x ∈ A.Ω → Level F W l U → (∀ᶠ p in U, 0 < V p) →
    Has (m + 1) A θ (ω · |>.1) ε U → ∃ t, Beside A t x ∧ (t ^ 6 ≤ Thom.rho x → ‖F.cls (F.near F.z U) θ‖ ≤ ε * (3 * rate F ^ (m + 1) + 1)) ∧ (Thom.rho x ≤ 2 * t ^ 6 →
      (‖F.cls (F.near F.z U) θ‖ ≤ ε * (3 * rate F ^ (m + 1) + 1) ∧ |(f x.1).re| * (I + 2) ^ q ≤ ε) ∨
      ∃ i < I, F.z ≤ᶠ[U] π.e i ∧ Moderate A.Γ ((I + 2) ^ C) x ∧ ‖F.cls (F.near F.z U) (θ - (f x.1).re • π.Θ i)‖ ≤ ε * (3 * rate F ^ (m + 1) + 1)) := by
  obtain ⟨⟨a, low, lC⟩, e, thom⟩ := And.intro ((slender.exists_low fit one).and (eventually_gt_atTop C)).exists fit.exists_thom
  have := rate_pos (F := F)
  have late s {δ : ℝ} (p : 0 < δ) := (tendsto_sum_nat_add fun i => |π.c i| * (i + 2) ^ s).eventually_le_const p
  obtain ⟨I, first⟩ := eventually_atTop.1 (late q pε)
  obtain ⟨T, pT, total⟩ := exists_ge_ge 0 (∑' i, |π.c (i + 0)| * (↑(i + 0) + 2) ^ 0)
  obtain ⟨k, k₁, k₂⟩ := ((convex_divisor_aux_of_bounded (2 * · ^ C)).and (convex_divisor_aux_of_bounded fun L => (L ^ a) ^ b + T * (((L ^ a) ^ b) ^ e * (2 + ((L ^ a) ^ b) ^ e)))).exists
  refine ⟨I, ?_⟩
  filter_upwards [eventually_exp k one_pos, eventually_exp k pε, late (a * b) (pow_pos pε 2), eventually_gt_atTop I] with l s₁ s₂ last large U x θ conv mem level on has
  obtain ⟨t, beside, lt, -, low⟩ := low conv mem level on
  have two : (2 : ℝ) ≤ l + 2 := by simp
  obtain ⟨y, same, p, good, bounds⟩ := shape.good beside (two.trans (le_self_pow₀ (by linarith) (by omega))) low
  refine ⟨t, beside, ?_⟩
  replace conv := converges_same conv same; replace beside := beside.same fit same
  obtain ⟨⟨w, sum, cov⟩, v, form, size⟩ := And.intro (covers y (conv.mem_points beside.mem on)) (has y beside.mem conv)
  have pt := beside.pos
  grw [← lt, ← k₁ _ two] at s₁; grw [← lt, ← k₂ _ two] at s₂
  have small : (((l + 2) ^ a) ^ b) * t ≤ ε := s₂.trans' (by gcongr; simp; positivity)
  have norm {θ v} (f : HasForm A y (m + 1) θ v) (s : Size (A.short y) (2 * (m + 1)) v (3 * ε)) : ‖F.cls (F.near F.z U) θ‖ ≤ ε * (3 * rate F ^ (m + 1)) :=
    (f.norm_le conv beside.mem level.pos s).trans_eq (by ring)
  have edge (h : t ^ 6 ≤ Thom.rho y) := norm form (sub_sub_cancel (ω y).1 v ▸ ((good.edge h).sub size).of_le (by linarith))
  have tail {i} := abs_le_tail (i := i) sum (cov · |>.abs_le) rapid.summable
  rw [← rho_same same] at bounds ⊢; rw [← fixed same]
  refine ⟨fun h => by linarith [edge h], fun core => ?_⟩
  by_cases! h : ∃ i < l, w i y.1 ≠ 0
  swap
  · refine .inl ⟨le_trans ((le_total (t ^ 6) _).elim edge fun core => ?_) (by linarith), (tail (fun j lt => h j (by omega)) q).trans (first I le_rfl)⟩
    obtain ⟨close, S, short, le⟩ := good.core core
    have := short.nonneg
    have : |(f y.1).re| * S ≤ ε := le_of_sq_le_sq (by
      grw [← last, ← tail h, pow_mul, ← le, ← Complex.abs_re_le_norm]; linarith) pε.le
    refine norm (by simpa using hasForm_sub form (hasForm_smul (Tubes.hasForm_imaginary (A := A) beside.mem) (f y.1).im) : HasForm A y _ θ (v - ((f y.1).im : ℂ) • Complex.I • thomForm y)) ?_
    convert (size.neg.plus (close.plus (short.smul (f y.1).re))).of_le (d := 3 * ε) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith) using 1
    linear_combination (norm := module) (-(f y.1).re_add_im) • thomForm y
  obtain ⟨i, ⟨li, ne⟩, least⟩ := Nat.findX h
  replace least j (lt : j < i) : w j y.1 = 0 := not_not.1 fun ne => least j lt ⟨by omega, ne⟩
  have := Thom.rho_nonneg y
  have six : t ^ 6 ≤ t := pow_le_of_le_one pt.le beside.one (by simp)
  have inside : F.z ≤ᶠ[U] π.e i := by
    filter_upwards [le_near level.pos (Around.near (A := A) ((Eventually.and ((cov i).core (by
      grw [core, li, show ((l : ℝ) + 2) ^ C * (2 * t ^ 6) = 2 * (l + 2) ^ C * t * t ^ 5 by ring, s₁, one_mul, beside.eq, ← pow_mul]
      exact pow_le_pow_of_le_one pt.le beside.one (by simp))) (((cov i).smooth.continuous.comp continuous_fst).continuousAt.eventually_ne ne)).mono
        fun y h p a v => h.1 p a v h.2) conv beside.mem), on, level] with p a v d
    exact (le_mul_of_one_le_left (F.nonneg p) (by simp; omega)).trans (d.1.le.trans (a v))
  obtain ⟨thomic, -, mod : Moderate ..⟩ := (cov i).active.resolve_left fun off => by
    obtain ⟨p, a, b, c, d⟩ := (((off.near conv beside.mem).filter_mono (le_near level.pos)).and (on.and (level.pos.and inside))).exists
    linarith [a b]
  obtain ⟨c, re, close⟩ : ∃ c : ℂ, c.re = (f y.1).re ∧ Size (A.short y) (2 * (m + 1)) ((ω y).1 - c • thomForm y) ε := (le_total (t ^ 6) _).elim (fun h =>
    have le : Thom.rho y ≤ 1 := by grw [core, six, ← s₁, ← one_le_pow₀ (a := (l + 2 : ℝ)) (by linarith), mul_one]
    ⟨(f y.1).re, rfl, ((good.edge h).sub (((thom beside (bounds le ((mod.same same).mono (by grw [li]; exact pow_le_pow_right₀ (by linarith) lC.le))) p le).2 h).smul _)).of_le (by
      grw [Complex.norm_real, Real.norm_eq_abs, show |(f y.1).re| ≤ T by simpa using (tail (i := 0) nofun 0).trans total, core, six]; linarith)⟩)
    fun h => ⟨_, rfl, (good.core h).1.of_le small⟩
  have near := norm (hasForm_sub form (thomic c)) (sub_sub_sub_cancel_left _ v (ω y).1 ▸ (close.sub size).of_le (by linarith))
  rw [re] at near
  obtain lt | le := lt_or_ge i I
  · exact .inr ⟨i, lt, inside, (mod.same same).mono (by grw [lt]), by linarith⟩
  refine .inl ⟨?_, (tail (fun j lt => least j (by omega)) q).trans (first I le_rfl)⟩
  grw [← sub_add_cancel θ ((f y.1).re • π.Θ i), map_add, norm_add_le, near, map_smul, norm_smul, (rapid.bounded i).cls, Real.norm_eq_abs, tail least, first i le]; linarith

variable (domain : A.Ω = Polar.domain _ y₀) (uniform : Single.IsUniform A) (cont : ContinuousOn (fun x : Point _ => f x.1) (Newton.dom _))
include domain uniform cont

set_option maxHeartbeats 800000 in
theorem eventually_bandForm_continuous {L} (round : ∀ i j, ∀ ε > 0, ∀ᶠ h in 𝓝 1, ∀ {Y} {U : Ultrafilter Y} {ρ σ} (B : Twin (big F Z H) U ρ σ),
      Turns (n := m + 2) L ρ σ h → F.z ≤ᶠ[U.map ρ] π.e i → F.z ≤ᶠ[U.map σ] π.e j → B.Close (π.Θ i) (π.Θ j) ε) (pε : 0 < ε) :
    ∀ᶠ h in 𝓝 1, ∀ {Y} {U : Ultrafilter Y} {ρ σ} (B : Twin (big F Z H) U ρ σ) {x l θ ξ}, Carries A ρ σ h → Turns L ρ σ h → A.Converges (U.map ρ) x → x ∈ A.Ω →
      (Level F W l (U.map ρ) ∧ ∀ᶠ p in U.map ρ, 0 < V p) → (Level F W l (U.map σ) ∧ ∀ᶠ p in U.map σ, 0 < V p) →
      Has (m + 1) A θ (ω · |>.1) (ε / 2) (U.map ρ) → Has (m + 1) A ξ (ω · |>.1) (ε / 2) (U.map σ) → B.Close θ ξ (ε * (4 * rate F ^ (m + 1) + 3)) := by
  obtain ⟨I, value⟩ := exists_value slender fit one shape rapid fixed covers (half_pos pε)
  obtain ⟨k, value⟩ := eventually_atTop.1 value
  obtain ⟨w, piece, close⟩ := exists_piece slender fit one shape k (half_pos pε)
  obtain ⟨K, sub, compact, support⟩ := piece.compact
  obtain ⟨R, within⟩ := (exists_within compact fun x i => ⟨(A.ne (sub i)).1, (A.ne (sub i)).2.2⟩).exists
  obtain ⟨S, pS, modest⟩ : ∃ S ≥ 0, ∀ {x t}, Beside A t x → Thom.rho x ≤ 2 * t ^ 6 → Moderate A.Γ ((I + 2) ^ C) x → ∃ y, Same A.Γ x y ∧ Within S y := by
    have one : (1 : ℝ) ≤ (I + 2) ^ C := one_le_pow₀ (by linarith [I.cast_nonneg (α := ℝ)])
    generalize (I + 2 : ℝ) ^ C = T at one
    have le : 2 * T ≤ (m + 2 : ℕ) * (2 * T) := le_mul_of_one_le_left (by linarith) (by norm_cast; omega)
    refine ⟨(m + 2 : ℕ) * ((m + 2 : ℕ) * (2 * T)), by positivity, fun {x t} beside core ⟨γ, i, g, inv⟩ => ?_⟩
    obtain ⟨y, same, e, p⟩ := exists_unit beside.inDom i
    rw [← e] at g inv
    have d := (beside.same fit same).inDom
    grw [← rho_same same, pow_le_one₀ beside.pos.le beside.one, mul_one] at core
    replace core := core.trans' (le_mul_of_one_le_right (Thom.len_nonneg _) (p ▸ (pi_norm_le_iff_of_nonneg (Thom.len_nonneg _)).2 (Newton.norm_le_len _)))
    exact ⟨y, same, within_of_modest ⟨by linarith, p, d.2, norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, by grw [Thom.α_le d g, core]⟩⟩, fun i j => by linarith [inv i j]⟩⟩
  obtain ⟨T, top⟩ := (isCompact_within (2 * S)).exists_bound_of_continuousOn (cont.mono fun _ w => ⟨w.ne, w.det⟩)
  have pos : 0 ≤ ε * rate F ^ (m + 1) := by have := rate_pos (F := F); positivity
  filter_upwards [eventually_slight, eventually_rho, eventually_close (m := m + 1) (Z := Z) (H := H) fit domain uniform piece.smooth.continuous.continuousOn R pε,
    (range I).eventually_all.2 fun i _ => (range I).eventually_all.2 fun j _ => round i j (ε / (|T| + 1)) (by positivity),
    (isCompact_within (2 * S)).eventually_forall_of_forall_eventually (x₀ := (1 : Matrix _ _ ℂ)) (P := fun h x => ‖f (move h 1 x).1 - f x.1‖ ≤ ε / (I + 2) ^ q) fun x i =>
      have c := (cont.continuousAt (Newton.isOpen_dom.mem_nhds ⟨i.ne, i.det⟩)).tendsto
      ((c.comp (tendsto_move x)).sub (c.comp (continuous_snd.tendsto _))).norm.eventually_le_const (by rw [sub_self, norm_zero]; positivity)]
    with h slight ratio shallow round steady Y U ρ σ B x l θ ξ carries turns conv i ⟨l₁, o₁⟩ ⟨l₂, o₂⟩ h₁ h₂
  have j : move h 1 x ∈ A.Ω := domain ▸ move_mem slight.unit (domain ▸ i)
  obtain lt | le := lt_or_ge l k
  · have has {U θ} (level : Level F W l U) (on : ∀ᶠ p in U, 0 < V p) (h : Has (m + 1) A θ (ω · |>.1) (ε / 2) U) : Has (m + 1) A θ w ε U := fun y i conv =>
      (h y i conv).imp fun v => .imp_right fun s => by
        simpa [Norm.jet] using s.sub (close lt level on i conv).1
    exact B.mono (shallow B carries conv i (has l₁ o₁ h₁) (has l₂ o₂ h₂) fun v _ => (eq_or_ne (w v) 0).elim
      (fun z => ⟨v, ⟨1, one_mem _, 1, 1, by simp⟩, .inr (z ▸ .of_le .zero pε.le)⟩) fun ne => (support v ne).imp fun y h => ⟨h.2, .inl (within y h.1)⟩) (by linarith)
  obtain ⟨⟨t, b₁, e₁, c₁⟩, s, b₂, e₂, c₂⟩ := And.intro (value l le conv i l₁ o₁ h₁) (value l le (carries.converges conv) j l₂ o₂ h₂)
  obtain rfl : t = s := (pow_left_inj₀ (n := 8) b₁.pos.le b₂.pos.le (by simp)).1 (by rw [← b₁.eq, ← b₂.eq, Tubes.y_move slight.unit (by simp)])
  have m₁ := (h₁ x i conv).choose_spec.1.mem; have m₂ := (h₂ _ j (carries.converges conv)).choose_spec.1.mem
  have small le := B.of_norm (a := ε * (4 * rate F ^ (m + 1) + 3)) (polys_big m₁) (polys_big m₂) 
    ((add_le_add (norm_big (l := F.near F.z (U.map ρ)) m₁) (norm_big (l := F.near F.z (U.map σ)) m₂)).trans le)
  by_cases! edge : t ^ 6 ≤ Thom.rho x ∧ t ^ 6 ≤ Thom.rho (move h 1 x)
  · exact small (by linarith [e₁ edge.1, e₂ edge.2])
  obtain ⟨r₁, r₂⟩ : Thom.rho x ≤ 2 * t ^ 6 ∧ Thom.rho (move h 1 x) ≤ 2 * t ^ 6 := by
    have := And.intro (ratio x (A.ne i) (A.ne j)) (pow_pos b₁.pos 6)
    generalize t ^ 6 = s at this edge; clear * - this edge; grind
  have near (mod : Moderate A.Γ ((I + 2) ^ C) x ∨ Moderate A.Γ ((I + 2) ^ C) (move h 1 x)) : |(f x.1).re| ≤ |T| + 1 ∧ |(f (move h 1 x).1).re - (f x.1).re| * (I + 2) ^ q ≤ ε := by
    obtain ⟨y, same, w⟩ : ∃ y, Same A.Γ x y ∧ Within (2 * S) y := mod.elim (modest b₁ r₁ · |>.imp fun _ => .imp_right (·.mono (by linarith))) fun mod =>
      let ⟨_, same, w⟩ := modest b₂ r₂ mod; let ⟨y, same, e⟩ := exists_same same; ⟨y, same, slight.within (e ▸ w)⟩
    rw [← fixed same, ← fixed (same_move same), ← le_div_iff₀ (by positivity)]
    exact ⟨by linarith [Complex.abs_re_le_norm (f y.1), top y w, le_abs_self T], (Complex.abs_re_le_norm _).trans (steady y w)⟩
  have change {l θ c i} (lt : i < I) (d : ℝ) : ‖F.cls l (θ - d • π.Θ i)‖ ≤ ‖F.cls l (θ - c • π.Θ i)‖ + |c - d| * (I + 2) ^ q := by
    grw [← sub_add_sub_cancel θ (c • π.Θ i), ← sub_smul, map_add, norm_add_le, map_smul, norm_smul, (rapid.bounded i).cls, Real.norm_eq_abs]; gcongr
  have mem {θ} (m : θ ∈ F.polys) (c : ℝ) i := sub_mem m (F.polys.smul_mem (rapid.bounded i).mem c)
  obtain ⟨⟨s₁, f₁⟩ | ⟨i, li, on₁, mod₁, s₁⟩, ⟨s₂, f₂⟩ | ⟨j, lj, on₂, mod₂, s₂⟩⟩ := And.intro (c₁ r₁) (c₂ r₂)
  · exact small (by linarith)
  swap
  · have := (change li 0).trans (add_le_add ((change li _).trans (add_le_add s₁ (abs_sub_comm (f x.1).re _ ▸ (near (.inl mod₁)).2))) ((sub_zero (f _).re).symm ▸ f₂))
    rw [zero_smul, sub_zero] at this; exact small (by linarith)
  · have := (change lj 0).trans (add_le_add ((change lj _).trans (add_le_add s₂ (near (.inr mod₂)).2)) ((sub_zero (f _).re).symm ▸ f₁))
    rw [zero_smul, sub_zero] at this; exact small (by linarith)
  exact B.near (B.smul (f x.1).re (round i (mem_range.2 li) j (mem_range.2 lj) B turns on₁ on₂)) (polys_big (mem m₁ _ _)) (polys_big (mem m₂ _ _)) ((norm_big (mem m₁ _ _)).trans s₁)
    ((norm_big (mem m₂ _ _)).trans ((change lj _).trans (add_le_add s₂ (near (.inl mod₁)).2))) (by grw [(near (.inl mod₁)).1, mul_div_cancel₀ _ (by positivity)]; linarith)

end FormsAsCovers.Summit.Exact.Steady
