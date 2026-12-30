import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Levi
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Volume

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric ComplexConjugate
open scoped ContDiff

namespace Interpolation
variable {d : ℕ} {M : RiemannDomain d} {J : Type} {s s' o : J} {a b a' b' : J → ℂ} {r η : ℝ} {t : M → J → ℂ} {p : M}

def Close (s : J) (r : ℝ) (a b : J → ℂ) : Prop := b s ≠ 0 ∧ ∀ j, ‖b j / b s - a j / a s‖ ≤ r

theorem Close.mono (h : Close s η a b) (hr : η ≤ r) : Close s r a b := ⟨h.1, fun j => (h.2 j).trans hr⟩

theorem Close.norm_le (h : Close s r a b) (hr : r ≤ 1) (ha : ∀ j, ‖a j‖ ≤ ‖a s‖) (j : J) : ‖b j‖ ≤ 2 * ‖b s‖ := by
  have := (norm_sub_norm_le _ _).trans (h.2 j)
  rw [norm_div, norm_div] at this
  rw [← div_le_iff₀ (norm_pos_iff.2 h.1)]
  linarith [div_le_one_of_le₀ (ha j) (norm_nonneg _)]

theorem close_of_norm_sub_le (h0 : a s ≠ 0) (ha : ∀ j, ‖a j‖ ≤ 2 * ‖a s‖) (h : ∀ j, ‖b j - a j‖ ≤ η * ‖a s‖)
    (hη : η ≤ 1 / 2) : Close s (6 * η) a b := by
  have hp := norm_pos_iff.2 h0
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h s)) hp
  have hb : ‖a s‖ / 2 ≤ ‖b s‖ := by nlinarith [h s, norm_sub_norm_le (a s) (b s), norm_sub_rev (a s) (b s)]
  have hb0 : b s ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨hb0, fun j => ?_⟩
  calc _ = ‖((b j - a j) - a j / a s * (b s - a s)) / b s‖ := by congr 1; field_simp; ring
    _ ≤ (η * ‖a s‖ + 2 * ‖a s‖ / ‖a s‖ * (η * ‖a s‖)) / (‖a s‖ / 2) := by
      rw [norm_div]
      gcongr
      grw [norm_sub_le, norm_mul, norm_div, h j, h s, ha j]
    _ = _ := by field_simp; ring

theorem Close.trans (h : Close s r a b) (h₁ : Close s' r a' b) (h₂ : Close s' r a' b') (hr : r ≤ 1 / 8)
    (ha : ∀ j, ‖a j‖ ≤ ‖a s‖) : Close s (25 * r) a b' := by
  have hb := h.norm_le (by linarith) ha
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (h.2 s)
  have := h₁.1
  have := h₂.1
  have H : Close s (6 * (4 * r)) b fun j => b' j * (b s' / b' s') := by
    refine close_of_norm_sub_le h.1 hb (fun j => ?_) (by linarith)
    calc _ = ‖((b' j / b' s' - a' j / a' s') - (b j / b s' - a' j / a' s')) * b s'‖ := by
          rw [sub_sub_sub_cancel_right]; congr 1; field_simp
      _ ≤ (r + r) * (2 * ‖b s‖) := by grw [norm_mul, norm_sub_le, h₂.2 j, h₁.2 j, hb s']
      _ = _ := by ring
  refine ⟨left_ne_zero_of_mul H.1, fun j => ?_⟩
  have := H.2 j
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul H.1)] at this
  linarith [h.2 j, norm_sub_le_norm_sub_add_norm_sub (b' j / b' s) (b j / b s) (a j / a s)]

theorem isClosed_close (ht : ∀ j, Continuous (t · j)) (h1 : ∀ p, t p o = 1) : IsClosed {p | Close s r a (t p)} := by
  have : {p | Close s r a (t p)} = ⋂ j, {p | ‖t p j - t p s * (a j / a s)‖ ≤ r * ‖t p s‖} := by
    ext p
    simp only [Close, mem_ofPred_eq, mem_iInter]
    by_cases h : t p s = 0
    · exact iff_of_false (fun h' => h'.1 h) fun h' => absurd (h' o) (by simp [h, h1])
    · simp only [div_sub' h, norm_div, div_le_iff₀ (norm_pos_iff.2 h), ne_eq, h, not_false_eq_true, true_and]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (((ht j).sub ((ht s).mul continuous_const)).norm)
    (continuous_const.mul (ht s).norm)

def IsSeparated (t : M → J → ℂ) (r : ℝ) (S : Finset M) : Prop :=
  ∀ z ∈ S, ∀ z' ∈ S, ∀ (s : J) (V : Set M), (∀ j, ‖t z j‖ ≤ ‖t z s‖) → IsPreconnected V → z ∈ V → z' ∈ V →
    (∀ p ∈ V, Close s r (t z) (t p)) → t z = t z'

variable [Fintype J]

theorem close_of_norm_le (h1 : a o = 1) (ha : ∀ j, ‖a j‖ ≤ ‖a s‖) (h : ‖b - a‖ ≤ η) (hη : η ≤ 1 / 2) :
    Close s (6 * η) a b := by
  have hs : 1 ≤ ‖a s‖ := by simpa [h1] using ha o
  exact close_of_norm_sub_le (norm_pos_iff.1 (by linarith)) (fun j => by linarith [ha j])
    (fun j => ((norm_le_pi_norm (b - a) j).trans h).trans
      (le_mul_of_one_le_right ((norm_nonneg _).trans h) hs)) hη

def sqDist (s : J) (a b : J → ℂ) : ℝ := ∑ j, ‖b j / b s - a j / a s‖ ^ 2

theorem sqDist_nonneg : 0 ≤ sqDist s a b := by unfold sqDist; positivity

theorem close_sqrt (h : b s ≠ 0) : Close s √(sqDist s a b) a b :=
  ⟨h, fun j => Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖b j / b s - a j / a s‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))⟩

theorem Close.sqDist_le (h : Close s r a b) : sqDist s a b ≤ Fintype.card J * r ^ 2 :=
  (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h.2 j) 2).trans (by simp)

theorem Close.norm_sub_le (h : Close s r a b) (ha : a o = 1) (hb : b o = 1) (hab : ‖b - a‖ ≤ 1) :
    ‖b - a‖ ≤ 4 * ‖a‖ ^ 2 * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h.2 s)
  have h1 : 1 ≤ ‖a‖ := by simpa [ha] using norm_le_pi_norm a o
  have h2 : ‖b s‖ ≤ 2 * ‖a‖ := by linarith [norm_le_pi_norm b s, norm_sub_norm_le b a]
  have := h.1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  calc _ = ‖b s * ((b j / b s - a j / a s) - a j * (b o / b s - a o / a s))‖ := by
        rw [ha, hb, Pi.sub_apply]; congr 1; field_simp; ring
    _ ≤ 2 * ‖a‖ * (1 * r + ‖a‖ * r) := by
        grw [norm_mul, _root_.norm_sub_le, norm_mul, h.2 j, h.2 o, norm_le_pi_norm a j, h2, one_mul]
    _ ≤ 2 * ‖a‖ * (‖a‖ * r + ‖a‖ * r) := by gcongr
    _ = _ := by ring

def potential (t : M → J → ℂ) (p : M) : ℝ := Real.log (∑ j, ‖t p j‖ ^ 2)

theorem sq_le_sum (a : J → ℂ) (j : J) : ‖a j‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2 :=
  Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem smoothPshAt_potential (ht : ∀ j, SmoothAt ℂ (t · j) p) (h : t p s ≠ 0) : SmoothPshAt (potential t) p :=
  smoothPshAt_log_sum_norm_sq (u := fun j q => t q j) (fun j _ => ht j)
    (lt_of_lt_of_le (by positivity) (sq_le_sum (t p) s)).ne'

theorem lagrange (a b : J → ℂ) : ∑ i, ∑ j, ‖a i * b j - a j * b i‖ ^ 2 =
    2 * ((∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 - ‖∑ i, conj (a i) * b i‖ ^ 2) := by
  have (i j : J) : ‖a i * b j - a j * b i‖ ^ 2 = ‖a i‖ ^ 2 * ‖b j‖ ^ 2 + ‖b i‖ ^ 2 * ‖a j‖ ^ 2 -
      2 * ((conj (a i) * b i).re * (conj (a j) * b j).re + (conj (a i) * b i).im * (conj (a j) * b j).im) := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Complex.sq_norm (∑ _, _), Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem norm_diff_div_sq_le (ht : ∀ j, SmoothAt ℂ (t · j) p) (h : t p s ≠ 0) (j : J) (ξ : Fin d → ℂ) :
    ‖diff (fun q => t q j / t q s) p ξ‖ ^ 2 ≤
      2 * ((∑ j, ‖t p j‖ ^ 2) / ‖t p s‖ ^ 2) ^ 2 * levi (potential t) p ξ := by
  have hS : 0 < ∑ j, ‖t p j‖ ^ 2 := lt_of_lt_of_le (by positivity) (sq_le_sum (t p) s)
  have h1 := diff_mul ξ ((ht j).div (ht s) h).real (ht s).real
  rw [diff_congr (g := (t · j)) (((ht s).continuousAt.eventually_ne h).mono fun q hq => div_mul_cancel₀ _ hq)] at h1
  let b i := diff (t · i) p ξ
  have h2 := (sq_le_sum (fun j => t p s * b j - t p j * b s) j).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖t p i * b j - t p j * b i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ s))
  rw [lagrange] at h2
  have h3 : diff (fun q => t q j / t q s) p ξ = (t p s * b j - t p j * b s) / t p s ^ 2 := by
    simp only [b]; rw [h1]; field_simp; ring
  unfold potential
  grw [levi_log_sum_norm_sq ξ (u := fun j q => t q j) (fun j _ => ht j) hS.ne', h3, norm_div, div_pow, h2, norm_pow]
  exact le_of_eq (by simp only [b]; field_simp)

theorem exists_truncated_log {c : ℝ} (hc : 0 < c) (hc1 : 2 * c ≤ 1) : ∃ (G : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ ∀ y > 0,
    ContDiffAt ℝ ∞ G y ∧ G y ≤ 0 ∧ (y ≤ c → G y = Real.log y) ∧ (2 * c ≤ y → G y = 0) ∧
      ∀ A B, 0 ≤ B → B ≤ y * A → 0 ≤ K * A + (deriv G y * A + deriv (deriv G) y * B) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨c, 2 * c, hc, by linarith⟩
  let G y := χ y * Real.log y
  have h1 : ∀ y > 0, ContDiffAt ℝ ∞ G y := fun y hy => χ.contDiffAt.mul (Real.contDiffAt_log.2 hy.ne')
  have h2 : ∀ y > 0, y ≤ c → G y = Real.log y := fun y hy h => by
    simp [G, χ.one_of_mem_closedBall (x := y) (by simpa [abs_of_pos hy])]
  have h3 : ∀ y, 2 * c ≤ y → G y = 0 := fun y h => by
    simp [G, χ.zero_of_le_dist (x := y) (by simpa using h.trans (le_abs_self y))]
  have h4 : ContDiffOn ℝ ∞ (deriv G) (Ioi 0) :=
    ContDiffOn.deriv_of_isOpen (fun y hy => (h1 y hy).contDiffWithinAt) isOpen_Ioi le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := c) (b := 2 * c)).exists_bound_of_continuousOn
    ((h4.continuousOn.prodMk (h4.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp))).mono
      fun y hy => hc.trans_le hy.1)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c ⟨le_rfl, by linarith⟩)
  refine ⟨G, 2 * K, by positivity, fun y hy => ⟨h1 y hy, ?_, h2 y hy, h3 y, fun A B hB hA => ?_⟩⟩
  · rcases le_total y 1 with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos χ.nonneg (Real.log_nonpos hy.le h)
    · exact (h3 y (by linarith)).le
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_right (hB.trans hA) hy
  rcases lt_or_ge y c with h | h
  · have : G =ᶠ[𝓝 y] Real.log := eventually_of_mem (Ioo_mem_nhds hy h) fun y hy => h2 y hy.1 hy.2.le
    rw [this.deriv_eq, this.deriv.deriv_eq, Real.deriv_log', deriv_inv,
      show y⁻¹ * A + -(y ^ 2)⁻¹ * B = (y * A - B) / y ^ 2 by field_simp; ring]
    have := sub_nonneg.2 hA
    positivity
  rcases lt_or_ge (2 * c) y with h' | h'
  · have : G =ᶠ[𝓝 y] fun _ => 0 := (eventually_ge_nhds h').mono h3
    simp only [this.deriv_eq, this.deriv.deriv_eq, deriv_const', zero_mul, add_zero]
    positivity
  · have := hK y ⟨h, h'⟩
    simp only [Prod.norm_mk, max_le_iff, Real.norm_eq_abs, abs_le] at this
    have hBA : B ≤ A := by nlinarith
    nlinarith [this.1.1, this.2.1]

theorem smoothPshAt_comp_sqDist (ht : ∀ j, SmoothAt ℂ (t · j) p) (h0 : t p s ≠ 0)
    (hs : ∀ j, ‖t p j‖ ≤ 2 * ‖t p s‖) {G : ℝ → ℝ} {K L ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hL : 32 * Fintype.card J ^ 3 * K ≤ L) (hG : ∀ y > 0, ContDiffAt ℝ ∞ G y)
    (hb : ∀ y > 0, ∀ A B, 0 ≤ B → B ≤ y * A → 0 ≤ K * A + (deriv G y * A + deriv (deriv G) y * B)) :
    SmoothPshAt (fun q => G (sqDist s a (t q) + ε) + L * potential t q) p := by
  let w j q := t q j / t q s - a j / a s
  have hw j : SmoothAt ℂ (w j) p := ((ht j).div (ht s) h0).sub (smoothAt_const _)
  have hy : 0 < ∑ j, ‖w j p‖ ^ 2 + ε := by positivity
  have hG' : ContDiffAt ℝ ∞ (fun y => G (y + ε)) (∑ j, ‖w j p‖ ^ 2) :=
    ContDiffAt.comp (g := G) _ (hG _ hy) (contDiffAt_id.add contDiffAt_const)
  have h1 : SmoothAt ℝ (fun q => G (∑ j, ‖w j q‖ ^ 2 + ε)) p :=
    (smoothPshAt_sum_norm_sq fun j _ => hw j).smoothAt.comp hG'
  have hP := smoothPshAt_potential ht h0
  have h2 := (smoothAt_const L).mul hP.smoothAt
  refine ⟨h1.add h2, fun ξ => le_of_le_of_eq ?_ (levi_add ξ h1 h2).symm⟩
  rw [levi_const_mul ξ hP.smoothAt, levi_comp_sum_norm_sq ξ (G := fun y => G (y + ε)) (fun j _ => hw j) hG',
    funext (deriv_comp_add_const G ε), deriv_comp_add_const (deriv G)]
  have hω := hP.nonneg ξ
  have h3 := hb _ hy (∑ j, ‖diff (w j) p ξ‖ ^ 2) (‖∑ j, conj (w j p) * diff (w j) p ξ‖ ^ 2) (sq_nonneg _)
    ((norm_sum_mul_sq_le _ _ _).trans (by simp only [Complex.norm_conj]; gcongr; linarith))
  have h4 : (∑ j, ‖t p j‖ ^ 2) / ‖t p s‖ ^ 2 ≤ 4 * Fintype.card J := by
    rw [div_le_iff₀ (by positivity)]
    exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hs j) 2).trans_eq (by simp; ring)
  have h5 : ∑ j, ‖diff (w j) p ξ‖ ^ 2 ≤ ∑ _j : J, 2 * (4 * Fintype.card J : ℝ) ^ 2 * levi (potential t) p ξ := by
    refine Finset.sum_le_sum fun j _ => ?_
    grw [← h4, ← norm_diff_div_sq_le ht h0 j ξ, diff_sub ξ ((ht j).div (ht s) h0).real (smoothAt_const _)]
    simp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h5
  linarith [mul_le_mul_of_nonneg_left h5 hK, mul_le_mul_of_nonneg_right hL hω]

theorem smoothPshAt_congr {φ ψ : M → ℝ} (h : SmoothPshAt φ p) (he : ψ =ᶠ[𝓝 p] φ) : SmoothPshAt ψ p :=
  ⟨h.smoothAt.congr he, fun ξ => levi_congr ξ he ▸ h.nonneg ξ⟩

instance instLocallyConnectedSpaceCarrier : LocallyConnectedSpace M := locallyConnectedSpace_iff_connected_subsets.2 fun p _ hV => by
  obtain ⟨r, hr, h, h'⟩ := exists_isSection_subset hV
  exact ⟨_, h.isOpen_image.mem_nhds ⟨_, mem_ball_self hr, sheet_proj p⟩,
    (convex_ball _ _).isPreconnected.image _ h.continuousOn, h'⟩

theorem isClosed_component {K : Set M} (hK : IsClosed K) (hp : p ∈ K) : IsClosed (connectedComponentIn K p) :=
  isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hp)) (closure_minimal (connectedComponentIn_subset _ _) hK))

theorem exists_pole_weight (d : ℕ) (o : J) (hr : 0 < r) : ∃ K : ℕ, ∀ᶠ ρ : ℝ in 𝓝 0,
    ∀ (M : RiemannDomain d) (t : M → J → ℂ), (∀ p j, SmoothAt ℂ (t · j) p) → (∀ p, t p o = 1) →
    ∀ S, IsSeparated t r S → ∀ η > 0, η ≤ ρ → ∃ ψ : M → ℝ, (∀ p, ψ p ≤ 0) ∧
      (∀ p, SmoothPshAt (fun q => ψ q + K * potential t q) p) ∧
      ∀ z ∈ S, ∀ V, IsPreconnected V → z ∈ V → (∀ p ∈ V, ‖t p - t z‖ ≤ ρ) → ∀ p ∈ V,
        ‖t p - t z‖ ^ 2 ≤ 16 * (‖t z‖ ^ 2) ^ 2 * Real.exp (ψ p) ∧
        (‖t p - t z‖ ≤ η → Real.exp (ψ p) ≤ (36 * Fintype.card J + 1) * η ^ 2) := by
  classical
  have : Nonempty J := ⟨o⟩
  obtain ⟨R, hR, hR1, hRr⟩ : ∃ R > 0, R ≤ 1 / 8 ∧ R ≤ r / 25 :=
    ⟨min (1 / 8) (r / 25), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨G, K, hK, hG⟩ := exists_truncated_log (c := R ^ 2 / 8) (by positivity) (by nlinarith)
  choose hG hG0 hGlog hAd_zero_mem hGlevi using hG
  choose σ hσ using fun a : J → ℂ => Finite.exists_max fun j => ‖a j‖
  refine ⟨⌈32 * Fintype.card J ^ 3 * K⌉₊, ?_⟩
  have hc : Continuous fun ρ : ℝ => Fintype.card J * (6 * ρ) ^ 2 + ρ ^ 2 := by fun_prop
  filter_upwards [eventually_le_nhds (show 0 < R / 6 by positivity),
    (hc.tendsto 0).eventually_le_const (u := R ^ 2 / 8) (by simp; positivity)] with ρ hρ hρ' M t ht h1 S hS η hη hηρ
  have hct j : Continuous (t · j) := continuous_of_smoothAt (ht · j)
  let N z := connectedComponentIn {p | Close (σ (t z)) R (t z) (t p)} z
  have hN {z p} (h : p ∈ N z) : Close (σ (t z)) R (t z) (t p) :=
    connectedComponentIn_subset {p | Close (σ (t z)) R (t z) (t p)} _ h
  have hz z : z ∈ N z := mem_connectedComponentIn
    ((close_of_norm_le (η := 0) (h1 z) (hσ _) (by simp) (by norm_num)).mono (by linarith))
  have hpos (a b : J → ℂ) : 0 < sqDist (σ a) a b + η ^ 2 := add_pos_of_nonneg_of_pos sqDist_nonneg (by positivity)
  obtain ⟨ψ, hψ, hψ0⟩ : ∃ ψ : M → ℝ, (∀ z ∈ S, ∀ p ∈ N z, ψ p = G (sqDist (σ (t z)) (t z) (t p) + η ^ 2)) ∧
      ∀ p, (∃ z ∈ S, p ∈ N z) ∨ ψ p = 0 := by
    refine ⟨fun p => if h : ∃ z ∈ S, p ∈ N z then G (sqDist (σ (t h.choose)) (t h.choose) (t p) + η ^ 2) else 0,
      fun z hzS p hp => ?_, fun p => or_iff_not_imp_left.2 fun h => dite_eq_right h⟩
    have h : ∃ z ∈ S, p ∈ N z := ⟨z, hzS, hp⟩
    refine (dite_eq_left h).trans ?_
    rw [hS z hzS _ h.choose_spec.1 _ (N z ∪ N h.choose) (hσ _)
      (isPreconnected_connectedComponentIn.union p hp h.choose_spec.2 isPreconnected_connectedComponentIn)
      (.inl (hz _)) (.inr (hz _))]
    rintro q (hq | hq)
    · exact (hN hq).mono (by linarith)
    · exact ((hN hp).trans (hN h.choose_spec.2) (hN hq) hR1 (hσ _)).mono (by linarith)
  refine ⟨ψ, fun p => ?_, fun p => ?_, fun z hzS V hV hzV hρV p hp => ?_⟩
  · obtain ⟨z, hzS, hp⟩ | h := hψ0 p
    exacts [hψ z hzS p hp ▸ hG0 _ (hpos _ _), h.le]
  · by_cases h : p ∈ ⋃ z ∈ S, N z ∩ {p | Close (σ (t z)) (R / 2) (t z) (t p)}
    · obtain ⟨z, hzS, hp, h⟩ := mem_iUnion₂.1 h
      have hNp : N z ∈ 𝓝 p := by
        simp only [N]
        rw [connectedComponentIn_eq hp]
        refine connectedComponentIn_mem_nhds (((hct _).continuousAt.eventually_ne h.1).and
          (eventually_all.2 fun j => ?_))
        exact (((hct j).continuousAt.div (hct _).continuousAt h.1).sub continuousAt_const).norm.eventually_le_const
          ((h.2 j).trans_lt (half_lt_self hR))
      exact smoothPshAt_congr (smoothPshAt_comp_sqDist (a := t z) (ht p) h.1 (h.norm_le (by linarith) (hσ _)) hK
        (pow_pos hη 2) (Nat.le_ceil _) hG hGlevi) (eventually_of_mem hNp fun q hq => by simp only [hψ z hzS q hq])
    · refine smoothPshAt_congr ((smoothPshAt_potential (s := o) (ht p) (by simp [h1])).const_mul
        (Nat.cast_nonneg ⌈32 * Fintype.card J ^ 3 * K⌉₊)) ?_
      filter_upwards [(isClosed_biUnion_finset fun z _ => (isClosed_component (isClosed_close hct h1) (hN (hz z))).inter
        (isClosed_close hct h1)).compl_mem_nhds h] with q hq
      rw [add_eq_right]
      obtain ⟨z, hzS, hq'⟩ | h := hψ0 q
      · refine (hψ z hzS q hq').trans (hAd_zero_mem _ (hpos _ _) (not_lt.1 fun hlt => hq (mem_iUnion₂.2 ⟨z, hzS, hq', ?_⟩)))
        exact (close_sqrt (hN hq').1).mono (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
      · exact h
  · have hC q (hq : q ∈ V) := close_of_norm_le (h1 z) (hσ _) (hρV q hq) (by linarith)
    have hpN : p ∈ N z := hV.subset_connectedComponentIn hzV (fun q hq => (hC q hq).mono (by linarith)) hp
    rw [hψ z hzS p hpN, hGlog _ (hpos _ _) (by grw [(hC p hp).sqDist_le, hηρ, hρ']), Real.exp_log (hpos _ _)]
    refine ⟨?_, fun h => by linarith [(close_of_norm_le (h1 z) (hσ _) h (by linarith)).sqDist_le]⟩
    grw [(close_sqrt (hC p hp).1).norm_sub_le (h1 z) (h1 p) (by linarith [hρV p hp]), mul_pow,
      Real.sq_sqrt sqDist_nonneg]
    nlinarith [sq_nonneg (‖t z‖ ^ 2 * η)]

end Interpolation

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
