import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Defs

noncomputable section
namespace FormsAsCovers.Summit.Height
open FormsAsCovers.Graph Set Filter Topology Complex
open Grand.Limit hiding Tame
open FormsAsCovers.Infinity.Patch (exists_taylor)
open FormsAsCovers.Near.Copy (whole isWhole)
open scoped ContDiff ComplexConjugate
variable {k : ℕ} {P : Type} [Divisors P] {S S' : Set P} {z f g φ ψ : P → ℝ} (hz : IsConvex z ∧ ∀ p, 0 ≤ z p)

include hz

theorem convex_of_lines {H K : P → ℝ} (dz : Dominates K z) (hf : Dominates H fun p => z p * f p) {M : ℝ}
    (h : ∀ p, ∃ a b, |a| ≤ M ∧ |b| ≤ M ∧ a + b * f p = g p ∧ ∀ q, a + b * f q ≤ g q) :
    IsConvex fun p => M * (K p + H p) + z p * g p := by
  refine (IsOperation.convex (M := M) (u := ![z, fun p => z p * f p]) (w := fun p => z p * g p) (H := ![K, H])
    (fun p => ?_) (Fin.forall_fin_two.2 ⟨dz, hf⟩)).congr (by simp)
  obtain ⟨a, b, ha, hb, e, l⟩ := h p
  refine ⟨![a, b], Fin.forall_fin_two.2 ⟨ha, hb⟩, by simp [← e]; ring, fun q => ?_⟩
  simp; linarith [mul_le_mul_of_nonneg_left (l q) (hz.2 q)]

theorem divisor_comp {B : ℝ} (bd : ∀ p, |f p| ≤ B) (hf : IsDivisor fun p => z p * f p) {F : ℝ → ℝ}
    (h : ContDiff ℝ ∞ F) : IsDivisor fun p => z p * F (f p) := by
  obtain ⟨H, hf⟩ := hf
  have key {G G' : ℝ → ℝ} (c : Continuous G) (c' : Continuous G') (l : ∀ p q, G (f p) + G' (f p) * (f q - f p) ≤ G (f q)) :
      IsDivisor fun p => z p * G (f p) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      (f := fun t => (G t - G' t * t, G' t)) (by fun_prop)
    have := convex_of_lines hz hz.1.dominates hf (g := fun p => G (f p)) fun p =>
      have m := norm_prod_le_iff.1 (hM _ (abs_le.1 (bd p)))
      ⟨_, _, m.1, m.2, by simp, fun q => by dsimp; linarith [l p q]⟩
    exact (this.isDivisor.sub ((hz.1.add hf.convex).isDivisor.const_mul M)).congr (by simp)
  obtain ⟨K, pK, T⟩ := exists_taylor h B
  have c := h.continuous
  have c' := h.continuous_deriv (by simp)
  refine ((key (G := fun t => F t + K * t ^ 2) (G' := fun t => deriv F t + 2 * K * t) (by fun_prop) (by fun_prop) fun p q => ?_).sub
    (key (G := fun t => K * t ^ 2) (G' := fun t => 2 * K * t) (by fun_prop) (by fun_prop) fun p q => ?_)).congr fun p => by ring
  · linarith [(abs_le.1 ((T _ (bd p)).2 _ (bd q))).1]
  · linarith [mul_nonneg pK (sq_nonneg (f q - f p))]

variable (S) in
def AgreeWithCoordinate : Subalgebra ℝ (P → ℝ) where
  carrier := {φ | ∃ f : P → ℝ, ((∃ B, ∀ p, |f p| ≤ B) ∧ IsDivisor fun p => z p * f p) ∧ ∀ p ∈ S, f p = φ p}
  add_mem' := fun ⟨f, ⟨⟨_, a⟩, d⟩, e⟩ ⟨g, ⟨⟨_, b⟩, d'⟩, e'⟩ =>
    ⟨f + g, ⟨⟨_, fun p => norm_add_le_of_le (E := ℝ) (a p) (b p)⟩, (d.add d').congr fun _ => (mul_add ..).symm⟩, fun p m => by simp [e p m, e' p m]⟩
  mul_mem' := fun ⟨f, ⟨⟨_, a⟩, d⟩, e⟩ ⟨g, ⟨⟨_, b⟩, d'⟩, e'⟩ => ⟨f * g, ⟨⟨_, fun p => norm_mul_le_of_le (α := ℝ) (a p) (b p)⟩, by
    have sq {f : P → ℝ} {B} (b : ∀ p, |f p| ≤ B) h := divisor_comp hz b h (F := (· ^ 2)) (by fun_prop)
    exact ((((sq (fun p => norm_add_le_of_le (E := ℝ) (a p) (b p)) ((d.add d').congr fun _ => (mul_add ..).symm)).sub (sq a d)).sub (sq b d')).const_mul 2⁻¹).congr
      fun p => by simp; ring⟩, fun p m => by simp [e p m, e' p m]⟩
  algebraMap_mem' c := ⟨fun _ => c, ⟨⟨_, fun _ => le_rfl⟩, (hz.1.isDivisor.const_mul c).congr fun _ => mul_comm ..⟩, fun _ _ => rfl⟩

variable {hz}

theorem on_congr : φ ∈ AgreeWithCoordinate S hz → S' ⊆ S → (∀ p ∈ S', φ p = ψ p) → ψ ∈ AgreeWithCoordinate S' hz | ⟨f, m, e⟩, l, e' => ⟨f, m, fun p h => (e p (l h)).trans (e' p h)⟩

theorem on_comp (h : φ ∈ AgreeWithCoordinate S hz) {c : ℝ} (pc : 0 < c) (l : ∀ p ∈ S, c ≤ φ p) {F : ℝ → ℝ} (s : ∀ t > 0, ContDiffAt ℝ ∞ F t) :
    (fun p => F (φ p)) ∈ AgreeWithCoordinate S hz := by
  obtain ⟨f, ⟨⟨B, bound⟩, d⟩, e⟩ := h
  have pos (t : ℝ) : 0 < t ^ 2 + expNegInvGlue (c - t) := by
    obtain rfl | ne := eq_or_ne t 0
    · simpa using expNegInvGlue.pos_of_pos pc
    · exact add_pos_of_pos_of_nonneg (by positivity) (expNegInvGlue.nonneg _)
  have smooth : ContDiff ℝ ∞ (F ∘ fun t => √(t ^ 2 + expNegInvGlue (c - t))) :=
    contDiff_iff_contDiffAt.2 fun t => (s _ (Real.sqrt_pos.2 (pos t))).comp t (.sqrt (by fun_prop) (pos t).ne')
  refine ⟨_, ⟨(exists_taylor smooth B).imp fun _ k p => (k.2 _ (bound p)).1.1, divisor_comp hz bound d smooth⟩, fun p m => ?_⟩
  simp [e p m, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (l p m)), pc.le.trans (l p m)]

theorem on_exp {D : P → ℝ} (h : IsDivisor D) (e : ∀ p ∈ S, 0 < z p ∧ φ p ≤ 0 ∧ D p = z p * φ p) :
    (fun p => Real.exp (φ p)) ∈ AgreeWithCoordinate S hz := by
  obtain ⟨H, dom⟩ := h.min .zero
  let t (p) := min (D p) 0 / z p
  have neg (p) : t p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_right ..) (hz.2 p)
  refine ⟨fun p => Real.exp (t p), ⟨⟨1, by simpa⟩, _, IsOperation.dominates (M := 1) (u := ![fun p => min (D p) 0, z])
    (H := ![H, z]) (fun p => ?_) zero_le_one (Fin.forall_fin_two.2 ⟨dom, hz.1.dominates⟩)⟩, fun p m => ?_⟩
  · obtain l | l := (hz.2 p).eq_or_lt
    · exact ⟨0, by simp, by simp [← l], fun q => by simpa using mul_nonneg (hz.2 q) (Real.exp_nonneg _)⟩
    refine ⟨![Real.exp (t p), Real.exp (t p) * (1 - t p)], Fin.forall_fin_two.2 ⟨by simp [neg], ?_⟩, by simp [t]; field_simp; ring, fun q => ?_⟩
    · change |Real.exp (t p) * (1 - t p)| ≤ 1
      grw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by linarith [neg p])), Real.one_sub_le_exp_neg, ← Real.exp_add]; simp
    obtain l | l := (hz.2 q).eq_or_lt
    · simpa [← l] using mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (min_le_right ..)
    have : Real.exp (t p) * (t q - t p + 1) ≤ Real.exp (t q) := by grw [Real.add_one_le_exp, ← Real.exp_add, add_sub_cancel]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this l.le)
    generalize t p = a
    simp [t]; field_simp; ring
  · obtain ⟨a, b, c⟩ := e p m
    change Real.exp (t p) = _
    simp [t, c, mul_nonpos_of_nonneg_of_nonpos a.le b, a.ne']

omit hz

theorem isCoord_of {z : P → ℝ} {f : P → ℂ} {B C : ℝ} (a : ∀ q, |(f q).re| ≤ B) (b : ∀ q, |(f q).im| ≤ C) (d : IsDivisor fun q => z q * (f q).re) (e : IsDivisor fun q => z q * (f q).im) :
    IsCoord z f :=
  ⟨⟨_, fun q => (norm_le_abs_re_add_abs_im _).trans (add_le_add (a q) (b q))⟩, fun c => isWhole.div.2 (((d.const_mul c.re).sub (e.const_mul c.im)).congr fun _ => by rw [mul_re]; ring)⟩

theorem sqLen_part (ι : Finset (Fin k)) (v) : sqLen (part ι v) = ∑ j ∈ ι, ‖v j‖ ^ 2 := by simp [sqLen, part, apply_ite]

variable (hz) in
include hz in
theorem exists_rays (pos : ∀ q ∈ S, 0 < z q) {α : P → Fin k → ℂ} {ι : Finset (Fin k)} {M : P → ℝ} (dM : IsDivisor M) (c C : ℝ)
    (logs : ∀ a b (s : Bool), ∃ V, IsDivisor V ∧ ∀ q ∈ S, Real.exp (V q / z q) = ‖α q a + α q b * if s then 1 else I‖ ^ 2)
    (near : ∀ q ∈ S, (∀ j ∈ ι, ‖α q j‖ ^ 2 ≤ Real.exp (M q / z q + C)) ∧ ∃ j ∈ ι, Real.exp (M q / z q - C) ≤ ‖α q j‖ ^ 2) :
    (∃ x, IsDivisor x ∧ (∀ q, z q = 0 → x q = M q) ∧ ∀ q ∈ S, x q = z q * (Real.log (sqLen (part ι (α q))) + c)) ∧
      ∀ i j, ∃ f, IsCoord z f ∧ ∀ q ∈ S, f q = ray (part ι (α q)) i j := by
  obtain ⟨w, ew⟩ : ∃ w : P → ℝ, ∀ q, w q = Real.exp (-(M q / z q + C) - 3) := ⟨_, fun _ => rfl⟩
  have pw q : 0 < w q := ew q ▸ Real.exp_pos _
  have key {a b} (ha : a ∈ ι) (hb : b ∈ ι) (s : Bool) : (fun q => w q * normSq (α q a + α q b * if s then 1 else I)) ∈ AgreeWithCoordinate S hz := by
    obtain ⟨V, dV, eV⟩ := logs a b s
    have eq q (m : q ∈ S) : Real.exp (-(M q / z q + C) - 3 + V q / z q) = w q * ‖α q a + α q b * if s then 1 else I‖ ^ 2 := by rw [Real.exp_add, eV q m, ew]
    refine on_congr (on_exp ((dV.sub dM).sub (hz.1.isDivisor.const_mul (C + 3))) fun q m => ⟨pos q m, ?_, ?_⟩) le_rfl fun q m => (eq q m).trans (by rw [Complex.sq_norm])
    · have : ‖α q a + α q b * if s then 1 else I‖ ^ 2 ≤ (3 + 1) * Real.exp (M q / z q + C) := by
        grw [norm_add_le, show ‖α q b * if s then 1 else I‖ = ‖α q b‖ by cases s <;> simp]
        linarith [(near q m).1 a ha, (near q m).1 b hb, sq_nonneg (‖α q a‖ - ‖α q b‖)]
      rw [← Real.exp_le_one_iff, eq q m, ew]
      grw [this, Real.add_one_le_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]; linarith
    · have := pos q m; field_simp; ring
  have sum : (fun q => w q * sqLen (part ι (α q))) ∈ AgreeWithCoordinate S hz :=
    on_congr (Subalgebra.sum_mem _ fun j m => Subalgebra.smul_mem _ (key m m true) 4⁻¹) le_rfl fun q _ => by
      rw [sqLen_part, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [Complex.sq_norm, normSq_apply]; ring
  have low q (m : q ∈ S) : Real.exp (-2 * C - 3) ≤ w q * sqLen (part ι (α q)) := by
    obtain ⟨j, mem, le⟩ := (near q m).2
    grw [ew, sqLen_part, ← Finset.single_le_sum (fun _ _ => sq_nonneg _) mem, ← le, ← Real.exp_add]; apply le_of_eq; ring_nf
  refine ⟨?_, fun i j => ?_⟩
  · obtain ⟨f, ⟨-, d⟩, e⟩ := on_comp sum (Real.exp_pos _) low (F := Real.log) fun t p => Real.contDiffAt_log.2 p.ne'
    refine ⟨_, (dM.add d).add (hz.1.isDivisor.const_mul (C + 3 + c)), by simp +contextual, fun q m => ?_⟩
    have := pos q m
    simp only [e q m]
    rw [Real.log_mul (pw q).ne' (right_ne_zero_of_mul ((Real.exp_pos _).trans_le (low q m)).ne'), ew, Real.log_exp]; field_simp; ring
  by_cases m : i ∈ ι ∧ j ∈ ι
  · have inv := on_comp sum (Real.exp_pos _) low (F := (·⁻¹)) fun t p => contDiffAt_inv _ p.ne'
    choose f d e using fun s => mul_mem inv (sub_mem (Subalgebra.smul_mem _ (key m.1 m.2 s) 2⁻¹) (Subalgebra.smul_mem _ (add_mem (key m.1 m.1 true) (key m.2 m.2 true)) 8⁻¹))
    refine ⟨fun q => ⟨f true q, f false q⟩, isCoord_of (d true).1.choose_spec (d false).1.choose_spec (d true).2 (d false).2, fun q mem => ?_⟩
    have := pw q
    apply Complex.ext <;> simp [e _ q mem, ray, part, m, normSq_apply] <;> field_simp <;> ring
  · exact ⟨0, ⟨⟨0, by simp⟩, fun _ => isWhole.div.2 (IsDivisor.zero.congr (by simp))⟩, fun q _ => by obtain m | m := not_and_or.1 m <;> simp [ray, part, m]⟩

end FormsAsCovers.Summit.Height
