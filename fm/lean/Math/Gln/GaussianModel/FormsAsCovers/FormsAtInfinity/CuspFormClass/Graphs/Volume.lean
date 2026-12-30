import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.VanishingSeriesShort
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.UnconditionalTest

namespace FormsAsCovers.Infinity.True.Single

open Filter Topology Matrix Metric Exact FormsAsCovers.Infinity.Norm
open Polar (pol move invar congruence)
open scoped ContDiff

variable {P : Type} {Y : Tests.Space P} {n m N : ℕ} {F : Fibre Y} {A : Norm.Atlas n F} {δ y₀ c d K R : ℝ} {x y : Point n} {Φ : Point n → ℝ} {t : ℂ} {good : Point n → Prop}

theorem der_le {h : Fn n} (t : Two h.1 x c) (one : 1 ≤ R) (r : ‖x‖ ≤ R) :
    ‖cx h x‖ ≤ c ∧ (∀ s a, ‖der s a (cx h) x‖ ≤ c * R) ∧ ∀ a b, ‖hessianMatrix (cx h) x a b‖ ≤ 2 * c * R ^ 2 := by
  have hc := (norm_nonneg _).trans (t 0 (by simp))
  have k (i) (l : i ≤ 2) (v) : ‖iteratedFDeriv ℝ i (cx h) x v‖ ≤ c * ∏ j, ‖v j‖ := ContinuousMultilinearMap.le_of_opNorm_le
    ((Complex.ofRealLI.norm_iteratedFDeriv_comp_left h.2.1.contDiffAt (mod_cast le_top)).trans_le (t i l)) _
  have k₁ (v) : ‖fderiv ℝ (cx h) x v‖ ≤ c * ‖v‖ := by simpa using k 1 (by simp) ![v]
  have k₂ (v w) : ‖fderiv ℝ (fderiv ℝ (cx h)) x v w‖ ≤ c * (‖v‖ * ‖w‖) := by simpa [iteratedFDeriv_two_apply] using k 2 le_rfl ![v, w]
  have w₁ (e v) : ‖Newton.wirtingerDeriv e (cx h) x v‖ ≤ c * ‖v‖ := by
    grw [Newton.wirtingerDeriv, norm_smul, norm_sub_le, norm_smul, k₁, k₁]; simp [norm_smul]; linarith
  have w₂ (e e' v w) : ‖Newton.wirtingerSecondDeriv e e' (cx h) x v w‖ ≤ c * (‖v‖ * ‖w‖) := by
    simp only [Newton.wirtingerSecondDeriv]
    grw [norm_smul, norm_add_le, norm_sub_le, norm_sub_le, norm_smul, norm_smul, norm_smul, k₂, k₂, k₂, k₂]; simp [norm_smul]; linarith
  simp only [norm_prod_le_iff] at r
  have p : 0 ≤ R := by linarith
  have len (s a) : ‖Norm.vec s a x‖ ≤ R := by
    have o (i j : Fin n) : ‖(Pi.single i 1 : Fin n → ℂ) j‖ ≤ 1 := by rw [Pi.single_apply]; split_ifs <;> simp
    have sl (t) : ‖slide x t‖ ≤ R := by rcases t with t | t <;> simp [slide, pi_norm_le_iff_of_nonneg p] <;> intro i j <;> grw [o, norm_le_pi_norm] <;> linarith
    rcases s <;> rcases a with a | a <;> simp only [Norm.vec, norm_neg, sl] <;> rcases a with a | a <;> simpa [dir, Pi.norm_single]
  refine ⟨by simpa using k 0 (by simp) 0, fun s a => by grw [der, w₁, len], fun a b => ?_⟩
  grw [hessianMatrix, curl_eq (smooth h), norm_sub_le, w₂, w₂, len, len, len, len]; linarith

theorem small_smul {u} (s : A.Small x m u c) (g : ContDiff ℝ ∞ u) (f : Uniform (A.short x) x K) {h : Fn n} (l₀ : ‖cx h x‖ ≤ d) (l₁ : ∀ s a, ‖der s a (cx h) x‖ ≤ d)
    (l₂ : ∀ a b, ‖hessianMatrix (cx h) x a b‖ ≤ d) : A.Small x m (fun x => cx h x • u x) (d * (1 + Fintype.card (Idx n) * K) ^ 2 * c) := by
  have := f.nonneg; have := s.1.nonneg; have := (norm_nonneg _).trans l₀
  obtain ⟨i, -, size⟩ := f
  have zero {k w} (s : Size (A.short x) k w c) := (s.smul (cx h x)).of_le (d := d * c) (by gcongr)
  have one {k w} (t) (s : Size (A.short x) k w c) : Size (A.short x) (k + 1) (by₁ (der t · (cx h) x) w) (Fintype.card (Idx n) * (d * (K * c))) := by
    rw [by₁_lower (der_mem (smooth h) (phase_invariant h) t) i]
    exact .sum fun a => ((s.mul (size a)).smul _).of_le (by grw [l₁])
  have two : Size (A.short x) (2 * m + 2) (by₂ (hessianMatrix (cx h) x) (u x)) (Fintype.card (Idx n) * (Fintype.card (Idx n) * (d * (K ^ 2 * c)))) := by
    have r := hessianMatrix_mem_horizontal (x := x) (smooth h) (phase_invariant h)
    rw [by₂_lower r (fun b => by convert neg_mem (r b) using 1; exact funext fun _ => (neg_sub ..).symm) i]
    exact (Size.smul (.sum fun b => .sum fun a => (((s.1.mul (size b)).mul (size a)).smul _).of_le (by grw [← l₂ a b]; linarith)) _).of_le
      (mul_le_of_le_one_left (by positivity) (by norm_num))
  have p : 0 ≤ Fintype.card (Idx n) * (d * (K * c)) := by positivity
  rw [Atlas.small_iff] at s ⊢
  simp only [Dif_Dif_smul (smooth h) g, Dif_smul (smooth h) g]
  exact ⟨(zero s.1).of_le (by linarith [two.nonneg]), fun t => (zero (s.2.1 t)).add (one t s.1) (by linarith [two.nonneg]),
    ((zero s.2.2).plus (one _ (s.2.1 _))).add (two.sub (one _ (s.2.1 _))) (by linarith)⟩

theorem same_self : Same A.Γ x x := ⟨1, one_mem _, 1, 1, by simp, by simp [Norm.translate, rescale]⟩

theorem eventually_same (s : Same A.Γ x y) (e : ∀ᶠ y in 𝓝 y, good y) : ∀ᶠ x in 𝓝 x, ∃ y, Same A.Γ x y ∧ good y := by
  obtain ⟨γ, m, s, t, u, rfl⟩ := s
  filter_upwards [(Norm.translateRescaleCLM γ.1 s t).continuous.tendsto x e] with z k using ⟨_, ⟨γ, m, s, t, u, rfl⟩, k⟩

structure Spotted (A : Norm.Atlas n F) (good : Point n → Prop) (K : ℝ) (Φ : Point n → ℝ) : Prop where
  same (x y : Point n) : Same A.Γ x y → Φ y = Φ x
  label : ∀ x ∈ A.Ω, ∃ y, Same A.Γ x y ∧ (Φ =ᶠ[𝓝 y] 0 ∨ good y ∧ ‖y.2.1‖ = 1 ∧ Mild Φ y K)

variable [NeZero n]

theorem small_volume (u : IsUniform A) (d) : ∃ E : ℕ, ∀ {R K Φ x} {t : ℂ}, x ∈ A.Ω → Modest R x → IsUnitScalingInvariant Φ → Mild Φ x K → ‖t‖ ≤ 1 →
    A.Small x d (volume d t Φ) (K * R ^ E) := by
  obtain ⟨C, frame⟩ := u.modest
  obtain ⟨T, T0, eta⟩ := exists_eta n d
  obtain ⟨E, last⟩ := pol fun R => 2 * R ^ 2 * (1 + Fintype.card (Idx n) * R ^ C) ^ 2 * (Fintype.card (Finset (Idx n)) * (T * (R ^ C) ^ (2 * d)))
  refine ⟨E, fun {R K Φ x t} mem b ph mild small => ?_⟩
  obtain ⟨p, α, det⟩ := A.ne mem
  replace frame := frame mem b
  have ⟨i, ne, _⟩ := frame
  obtain ⟨k, e⟩ := exists_chartLog ne α
  obtain ⟨f, g⟩ := Exact.exists_germ p α (mild.1.mono fun y s => ⟨s, fun c d e => ph c d e y⟩)
  have R1 : 1 ≤ R := by linarith [b.two]
  have K0 := mild.nonneg
  have shut := closed_hessProd fun _ : Fin d => k
  have closed (s) : Dif s (fun y => t • hessProd (fun _ : Fin d => k) y) = fun _ => 0 := by
    rw [shut.Dif_smul contDiff_const]; simp [← Pi.zero_def]
  have val := frame.form (w := t • Thom.etaPow n d x) (d := 2 * d) (fun _ => by rw [map_smul, etaPow_eq ⟨p, det⟩ ne e, radial_hessProd, smul_zero])
    (fun s ne => by simp [(Thom.etaPow_leaf d).2 x s ne]) T0 fun s _ => by grw [norm_le_pi_norm, norm_smul, small, one_mul, eta x ⟨p, det⟩ b.unit]
  rw [etaPow_eq ⟨p, det⟩ ne e] at val
  have u := (Atlas.small_iff (A := A) (u := fun y => t • hessProd (fun _ : Fin d => k) y)).2 ⟨val, fun s => by rw [closed]; exact .of_le .zero val.nonneg, by
    rw [closed, (closed_const₂ 0).closed]; exact .of_le .zero val.nonneg⟩
  obtain ⟨l₀, l₁, l₂⟩ := der_le (mild.congr g).2 R1 b.norm
  have up : K * R ≤ 2 * K * R ^ 2 := by nlinarith [mul_nonneg K0 (zero_le_one.trans R1)]
  refine ((small_smul u (shut.1.const_smul t) frame (l₀.trans (by nlinarith)) (fun s a => (l₁ s a).trans up) l₂).congr
    ((volume_eq ⟨p, det⟩ ne g e d t).mono fun y e => (smul_comm ..).trans e)).of_le ?_
  exact le_of_eq_of_le (by simp only [mul_assoc, mul_left_comm K]) (mul_le_mul_of_nonneg_left (last R b.two) K0)

namespace Spotted

variable (h : Spotted A good K Φ)
include h

theorem phase_invariant : IsUnitScalingInvariant Φ := fun c d e x => h.same _ _ ⟨1, one_mem _, c, d, e, by simp [Norm.translate]⟩

theorem contDiffAt (k : x ∈ A.Ω) : ContDiffAt ℝ ∞ (volume m t Φ) x := by
  obtain ⟨_, ⟨γ, g, c, d, u, rfl⟩, o⟩ := h.label x k
  have s : ContDiffAt ℝ ∞ Φ x := (ContDiffAt.comp (g := Φ) x (o.elim (Mild.zero · le_rfl |>.1) (·.2.2.1)).self_of_nhds
    ((Norm.translateRescaleCLM γ.1 c d).contDiff.restrict_scalars ℝ).contDiffAt).congr_of_eventuallyEq (.of_forall fun y => (h.same _ _ ⟨γ, g, c, d, u, rfl⟩).symm)
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt x s)).smul ((Thom.etaPow n _).smooth x ⟨(A.ne k).1, (A.ne k).2.2⟩)

theorem leaf : IsLeafForm (volume m t Φ) := by
  have leaf := (Thom.etaPow_leaf (n := n) m).1
  refine ⟨fun c d e u v x s => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [volume, Pi.smul_apply, mul_smul_comm, leaf.1 c d e u v, h.phase_invariant c d (by simp [u, v]) x]
  all_goals simp only [volume, map_smul, smul_comm _ (t * _), ← Finset.smul_sum, leaf.2, leaf.3, smul_zero]

theorem fixed (γ) (k : γ ∈ A.Γ) : FixedBy γ.1 (volume m t Φ) := fun x => by
  have := Thom.fixedBy_of (w := Thom.etaPow n m) (γ := γ) (fun x => by rw [← Newton.right_apply, Thom.right_etaPow]) x
  simp only [volume, map_smul, this, h.same x (Norm.translate γ.1 x) ⟨γ, k, 1, 1, by simp, by simp [rescale]⟩]

end Spotted

theorem small_zero (z : Φ =ᶠ[𝓝 x] 0) (p : 0 ≤ c) : A.Small x m (volume m t Φ) c := by
  have closed s : Dif s (fun _ : Point n => 0) = fun _ => 0 := funext ((closed_const₂ 0).closed s)
  refine .congr (v := fun _ => 0) ?_ (z.mono fun _ e => by simp [volume, e])
  simp only [Atlas.small_iff, closed]
  exact ⟨.of_le .zero p, fun _ => .of_le .zero p, .of_le .zero p⟩

theorem mem_same (fit : Fit A y₀) (m : x ∈ A.Ω) (s : Same A.Γ x y) : y ∈ A.Ω := by
  obtain ⟨p, α, det⟩ := A.ne m
  have : Thom.rho y ≠ 0 := rho_same s ▸ (mul_pos (Polar.len_pos' fun z => α (funext fun k => by simp [← Newton.sum_βC_mul ⟨p, det⟩, congrFun z])) (Polar.len_pos' p)).ne'
  refine fit.crude.mem ?_ ?_ (s.base.1 ▸ det) (s.base.2 ▸ fit.small m) <;> exact fun z => this (by simp [rho_eq, z, len])

theorem Spotted.limit (h : Spotted A (Bounds R) K Φ) (fit : Fit A y₀) {D} (inside : Thom.Inside A y₀ D) (le : ‖t‖ ≤ 1) : A.Limit D m (jet (volume m t Φ)) := by
  obtain ⟨M, y₁, q, lt, inside⟩ := inside
  obtain ⟨E, small⟩ := Exact.exists_small (F := ⟨F, 0, 1, le_rfl⟩) fit.crude m
  refine fit.crude.limit (δ := (max M 1)⁻¹) (by positivity) q lt (fun x m => ⟨inv_le_of_inv_le₀ (norm_pos_iff.2 (A.ne m.1).2.2) (le_max_of_le_left (by
    linarith [(inside x m).2, norm_nonneg (detAt x), norm_nonneg (yAt x)])), (inside x m).1⟩) (fun _ => h.contDiffAt) h.leaf
    (fun x s ne => by simp [volume, (Thom.etaPow_leaf m).2 x s ne]) h.fixed fun a => ⟨|K * R ^ E * R ^ a|, fun x mem => ?_⟩
  obtain ⟨y, s, z | ⟨b, one, mild⟩⟩ := h.label x mem.1 <;> have k := mem_same fit mem.1 s
  · obtain ⟨T, b⟩ := Thom.exists_bounds ⟨(A.ne k).1, (A.ne k).2.2⟩ (A.ne k).2.1
    exact ⟨y, T, s, b, small_zero z (by have := b.two; positivity)⟩
  exact ⟨y, R, s, b, (small k b one h.phase_invariant mild le).of_le ((le_div_iff₀ (by have := b.two; positivity)).2 (le_abs_self _))⟩

theorem exists_spot (group : A.Γ = congruence n N) (tiny : Tiny n N δ) (pos : 0 < δ) {B h a C} (s : Sized B h) (bit : Bit N δ h B K C a) (two : 2 ≤ B) (mem : x ∈ A.Ω) :
    a =ᶠ[𝓝 x] 0 ∨ ∃ y, Same A.Γ x y ∧ ‖y.2.1‖ = 1 ∧ dist (move h 1 y).1 unit < δ ∧ Sized (B + n * (B * 2)) (of y.1) := by
  obtain ⟨p, α, det⟩ := A.ne mem
  by_cases e : ∃ γ ∈ congruence n N, dist (move h γ.1 x).1 unit < δ
  swap
  · exact .inl ((eventually_ball s.1 det.isUnit (show δ / 8 < δ by linarith)).mono fun y l => by_contra fun ne => e ((bit.support ne).imp fun γ m => ⟨m.1, l _ m.2⟩))
  obtain ⟨y, same, one, d⟩ : ∃ y, Same A.Γ x y ∧ ‖y.2.1‖ = 1 ∧ dist (move h 1 y).1 unit < δ := by
    obtain ⟨γ, m, l⟩ := e
    refine ⟨_, ⟨γ, group ▸ m, (‖x.2.1‖ : ℂ)⁻¹, ‖x.2.1‖, by simp [p], rfl⟩, by simp [rescale, Norm.translate, norm_smul, p], ?_⟩
    rwa [Polar.move_rescale, Polar.translate_eq, Polar.move_move, mul_one, mul_one]
  have g := (s.inv.mul (tiny.sized d.le)).mono (b := B + n * (B * 2)) (by linarith)
  rw [move_fst, mul_one, nonsing_inv_mul_cancel_left _ _ s.1] at g
  exact .inr ⟨y, same, one, d, g⟩

theorem jetLE_bit (fit : Fit A y₀) (u : IsUniform A) (group : A.Γ = congruence n N) (tiny : Tiny n N δ) (pos : 0 < δ) (m C : ℕ) : ∃ E : ℕ, ∀ B ≥ 2,
    ∀ {h K a}, Sized B h → 0 < K → Bit N δ h B K C a → ∀ t : ℂ, ‖t‖ ≤ 1 → ∀ x ∈ A.Ω,
      ContDiffAt ℝ ∞ (volume m t fun x => a x * cutoff x) x ∧ A.JetLE x m (jet (volume m t fun x => a x * cutoff x) x) (K * B ^ E) := by
  obtain ⟨E₁, small⟩ := small_volume u m
  obtain ⟨E₂, cut⟩ := mild_cutoff n
  obtain ⟨E₃, big⟩ := pol fun B => B + n * (B * 2) + n * (3 * (B + n * (B * 2)))
  obtain ⟨E, last⟩ := pol fun B => 4 * (B ^ E₃) ^ C * (B ^ E₃) ^ E₂ * (B ^ E₃) ^ E₁
  refine ⟨E, fun B two h K a s k bit t le x mem => ?_⟩
  replace big := big B two; replace last := last B two
  generalize B ^ E₃ = R at big last
  have up : B + n * (B * 2) ≤ R := (le_add_of_nonneg_right (by positivity)).trans big
  have BR : B ≤ R := (le_add_of_nonneg_right (by positivity)).trans up
  have spot : Spotted A (Modest R) (4 * K * R ^ C * R ^ E₂) fun x => a x * cutoff x := by
    refine ⟨?_, fun x mem => ?_⟩
    · rintro x y same
      simp only [cutoff, rho_same same]
      obtain ⟨γ, m, c, d, e, rfl⟩ := same
      rw [Polar.translate_eq, bit.label (x := rescale c d (move 1 γ.1 x)) (y := move 1 γ.1 x) rfl, bit.fixed (group ▸ m)]
    obtain z | ⟨y, same, one, -, g⟩ := exists_spot group tiny pos s bit two mem
    · exact ⟨x, same_self, .inl (z.mono fun _ e => mul_eq_zero_of_left e _)⟩
    refine ⟨y, same, (le_total 3 ‖y.2.2 ᵥ* (of y.1)⁻¹‖).imp (fun l => (cutoff_zero ⟨norm_pos_iff.1 (one ▸ one_pos), g.1.ne_zero⟩ one l).mono
      fun _ => mul_eq_zero_of_right _) fun l => ?_⟩
    have α : ‖y.2.2 ᵥ* (of y.1)⁻¹ ᵥ* of y.1‖ ≤ R := (pi_norm_le_iff_of_nonempty _).2 fun i =>
      (norm_dot (fun j => (norm_le_pi_norm _ j).trans l) (g.2 · i)).trans ((le_add_of_nonneg_left (by positivity)).trans big)
    rw [vecMul_vecMul, nonsing_inv_mul _ g.1, vecMul_one] at α
    have b : Modest R y := ⟨by linarith, one, g.1.ne_zero, norm_prod_le_iff.2 ⟨norm_matrix.2 (g.mono up).2, norm_prod_le_iff.2 ⟨by linarith, α⟩⟩, (g.mono up).3⟩
    exact ⟨b, one, ((bit.mild R BR y b.norm (g.mono up)).mul (cut R b.two y b.norm (g.mono up) one)).mono (by linarith)⟩
  obtain ⟨y, same, o⟩ := spot.label x mem
  have k' := mem_same fit mem same
  refine ⟨spot.contDiffAt mem, (Atlas.Small.same ?_ same spot.leaf spot.fixed (exists_global (A.isOpen.mem_nhds k') fun _ => spot.contDiffAt)).jetLE⟩
  exact o.elim (small_zero · (by positivity)) fun o => (small k' o.1 spot.phase_invariant o.2.2 le).of_le (by grw [← last]; linarith)

theorem spotted_rest (group : A.Γ = congruence n N) (tiny : Tiny n N δ) (pos : 0 < δ) {B h a C} (two : 2 ≤ B) (s : Sized B h) (bit : Bit N δ h B K C a) :
    ∃ R c, Spotted A (Bounds R) c fun x => a x * (cutoff x - tips pos N h x) := by
  let χ := bump pos (0 : Fin n × Fin n → Fin n × Fin n → ℂ)
  obtain ⟨E₂, between⟩ := exists_between (n := n) pos
  obtain ⟨E₃, cut⟩ := mild_cutoff n
  obtain ⟨E₄, bum⟩ := exists_power ((χ.hasCompactSupport.hasTemperateGrowth χ.contDiff).comp temperate_invar)
  have up : B ≤ B + n * (B * 2) := le_add_of_nonneg_right (by positivity)
  obtain ⟨le, between⟩ := between _ (two.trans up)
  generalize (B + n * (B * 2)) ^ E₂ = R at le between
  have R2 : 2 ≤ R := by linarith
  refine ⟨R, 4 * (K * R ^ C * (R ^ E₃ + 2 * ((n * R) ^ 2 * R + 2) ^ E₄ * ((n * R) ^ 2 * R + 2) ^ 2)), ?_, fun x mem => ?_⟩
  · rintro x _ ⟨γ, m, c, d, e, rfl⟩
    rw [group] at m
    rw [phase_invariant_tips c d e, Polar.translate_eq, bit.label (x := rescale c d (move 1 γ.1 x)) (y := move 1 γ.1 x) rfl, bit.fixed m,
      tips, spread_move m, ← cutoff_move (γ := γ.1) (by simp) x]
    simp only [cutoff, Thom.rho_rescale, e, one_mul]
  obtain z | ⟨y, same, one, d, g⟩ := exists_spot group tiny pos s bit two mem
  · exact ⟨x, same_self, .inl (z.mono fun _ e => mul_eq_zero_of_left e _)⟩
  have eq : (fun x => a x * (cutoff x - tips pos N h x)) =ᶠ[𝓝 y] fun x => a x * (cutoff x - χ (invar (move h 1 x)).2) := (eventually_dist d).mono fun x d => by
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
    obtain ⟨γ, m, l⟩ := bit.support ne
    obtain rfl := tiny.rigid (h * of x.1) γ m (by simpa [move] using d) (le_trans l (by linarith))
    rw [tiny.tips_eq pos m d, tip, ContDiffBump.one_of_mem_closedBall (bump pos (origin n).1) ((dist_bare (δ := δ / 8) (v := invar (move h (1 : Matrix.SpecialLinearGroup (Fin n) ℂ).1 x))).1 l), one_mul]; rfl
  refine ⟨y, same, (between (s.mono up) g one).imp (fun e => eq.trans (e.mono fun _ e => by simp [e, χ])) fun b => ⟨b, one, ?_⟩⟩
  have : 0 ≤ (n * R) ^ 2 * R := by positivity
  have mv := (mild_move (by linarith) (s.mono (up.trans le)).2 (one_le R2) b.norm).mono (b := (n * R) ^ 2 * R + 2) (by linarith)
  exact (((bit.mild R (up.trans le) y b.norm (g.mono le)).mul ((cut R R2 y b.norm (g.mono le) one).sub
    (mv.comp (bum ((n * R) ^ 2 * R + 2) (by linarith) _ (by simpa using mv.2 0 (by simp))) (by linarith)))).congr eq).mono
      (by simp only [mul_assoc, le_rfl])

end FormsAsCovers.Infinity.True.Single
