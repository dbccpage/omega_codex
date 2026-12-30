import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.RayRescaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.Main

noncomputable section
namespace FormsAsCovers.Summit.Height.Step
open Filter TensorProduct Scope
open Real (exp log sigmoid exp_pos)
open Grand.Limit (Divisors)
variable {P I ι : Type} [Divisors P] [Fintype ι] {S : Scope P I} {f g u v w : I → P → ℝ}

def soft (u : ℝ) := log (1 + exp u)
def gain (w v : ℝ) := log (1 - exp w + exp v)

theorem exp_soft (u) : exp (soft u) = 1 + exp u := Real.exp_log (by positivity)
theorem one_le {w v} (le : w ≤ v) : 1 ≤ 1 - exp w + exp v := by linarith [Real.exp_le_exp.2 le]
theorem exp_gain {w v} (le : w ≤ v) : exp (gain w v) = 1 - exp w + exp v := Real.exp_log (one_pos.trans_le (one_le le))
theorem sigmoid_eq (u) : sigmoid u = exp u / (1 + exp u) := by rw [sigmoid, Real.exp_neg]; field_simp; ring

variable (S) in
def re : (I → P → ℝ) →+ S.C := .mk' (fun f => S.co fun i p => f i p) fun _ _ => by rw [← map_add]; congr; ext; simp

theorem re_one : re S 1 = 1 := co_one
theorem re_mul (h : f ∈ S.reals) (k : g ∈ S.reals) : re S (f * g) = re S f * re S g := .trans (congrArg S.co (by ext; simp)) (co_mul (coords_real h) (coords_real k))
theorem star_re (h : f ∈ S.reals) : star (re S f) = re S f := (co_star (coords_real h)).symm.trans (congrArg S.co (by ext; simp))

theorem tiny_mono {f g : I → P → ℂ} (h : S.Tiny g) (le : ∀ᶠ x in S.filter, 0 < S.z x.2 → ‖f x.1 x.2‖ ≤ ‖g x.1 x.2‖) : S.Tiny f :=
  fun k => ((h k).and le).mono fun _ h p => (h.2 p).trans (h.1 p)

theorem real (x : S.C) (h : x * star x = 0) : x = 0 := by
  obtain ⟨⟨f, m⟩, rfl⟩ := hom_surjective x
  rw [hom_eq, ← co_star m, ← co_mul m (star_mem m), co_eq_zero (mul_mem m (star_mem m))] at h
  rw [hom_eq, co_eq_zero m]
  exact fun k => (h (k * 2)).mono fun x h p => le_of_sq_le_sq (by simpa [pow_mul, sq] using h p) (by positivity)

theorem null_off {d} (m : d ∈ moderate P S.l) (h : f ∈ S.reals) (small : ∀ᶠ x in S.filter, 0 < S.z x.2 → d x.1 x.2 ≠ 0 → |f x.1 x.2| ≤ exp (-S.l x.1)) :
    S.cl d ⊗ₜ re S f ∈ S.greens.null := tmul_null fun k => by
  have one {g} (k : g ∈ S.reals) : S.greens.a (re S g * re S f) * S.cl d = 0 := by
    obtain ⟨n, le⟩ := k.1
    rw [← re_mul k h]; refine (congrArg (· * _) (a_real (mul_mem k h))).trans (cl_mul_small (mul_mem k h).2.1 m (small_of_exp one_pos 1 n (small.mono fun x h => ?_)))
    have pz : 0 ≤ S.z x.2 := S.unit.choose_spec.2.2 ▸ le_max_right ..
    split_ifs with e
    · rw [abs_zero]; positivity
    obtain z | p := pz.eq_or_lt
    · simp [← z]
    dsimp; grw [abs_mul, abs_mul, le, h p e, abs_of_pos p, neg_one_mul, one_mul, mul_comm]
  obtain ⟨⟨g, x⟩, rfl⟩ := hom_surjective k
  rw [hom_eq, show S.co g = re S (fun i p => (g i p).re) + Complex.I • re S fun i p => (g i p).im from
    .trans (congrArg S.co (by ext; simp [mul_comm Complex.I])) ((map_add ..).trans (congrArg _ (map_smul ..))), add_mul, smul_mul_assoc, map_add, map_smul, add_mul, smul_mul_assoc, one x.1, one x.2]
  simp

variable (S) in
def smooth : Subalgebra ℝ (I × ℝ → P → ℝ) where
  carrier := {f | ∃ f' : I × unitInterval → P → ℝ, S.IsPath (fun x p => f (x.1, x.2) p) (fun x p => f' x p) ∧ ∀ (x : I × unitInterval) p, HasDerivAt (fun t => f (x.1, t) p) (f' x p) x.2}
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, .symm ⟨fun x p => (b x p).add (d x p), by simpa using! a.add c⟩⟩
  mul_mem' := fun {f g} ⟨f', a, b⟩ ⟨g', c, d⟩ =>
    ⟨fun x p => f (x.1, x.2) p * g' x p + f' x p * g (x.1, x.2) p, by simpa using! a.mul c, fun x p => ((b x p).mul (d x p)).congr_deriv (add_comm ..)⟩
  algebraMap_mem' c := ⟨0, isPath_const (coords_real (S.reals.algebraMap_mem c)), fun _ _ => hasDerivAt_const ..⟩

section
variable {f : I × ℝ → P → ℝ} {φ : ℝ → ℝ} (h : f ∈ smooth S)

theorem smooth_const (h : g ∈ S.reals) : (g ·.1) ∈ smooth S := ⟨0, isPath_const (coords_real h), fun x p => hasDerivAt_const _ (g x.1 p)⟩

theorem smooth_time : (fun x _ => x.2) ∈ smooth S := ⟨1, isPath_time, fun _ _ => hasDerivAt_id _⟩

include h

theorem smooth_comp (t : φ.HasTemperateGrowth) : (fun x p => φ (f x p)) ∈ smooth S :=
  let ⟨_, a, b⟩ := h; ⟨_, a.comp t, fun x p => (t.1.differentiable (by simp) _).hasDerivAt.comp _ (b x p)⟩

theorem smooth_on (k : ContDiffOn ℝ (⊤ : ℕ∞) φ {0}ᶜ) (mem : ∀ (x : I × unitInterval) p, f (x.1, x.2) p ∈ Set.Icc 2⁻¹ 1) : (fun x p => φ (f x p)) ∈ smooth S := by
  obtain ⟨ψ, t, e⟩ := exists_temperate isOpen_compl_singleton k (isCompact_Icc (a := 2⁻¹) (b := 1)) (by simp)
  obtain ⟨f', a, b⟩ := smooth_comp h t
  exact ⟨f', by simpa only [fun x p => (e _ (mem x p)).eq_of_nhds] using a, fun x p =>
    (b x p).congr_of_eventuallyEq ((e _ (mem x p)).symm.comp_tendsto (h.choose_spec.2 x p).continuousAt)⟩

theorem smooth_exp (neg : ∀ (x : I × unitInterval) p, f (x.1, x.2) p ≤ 0) : (fun x p => exp (f x p)) ∈ smooth S := by
  convert sub_mem (smooth_on (smooth_comp (neg_mem h) temperate_sigmoid) (contDiffOn_inv ℝ) fun x p =>
    ⟨Real.sigmoid_zero ▸ Real.sigmoid_monotone (neg_nonneg.2 (neg x p)), Real.sigmoid_le_one _⟩) (one_mem _)
  simp [sigmoid]

theorem smooth_gain (hw : w ∈ S.reals) (neg : w ≤ 0) (le : ∀ (x : I × unitInterval) p, w x.1 p ≤ f (x.1, x.2) p) : (fun x p => gain (w x.1 p) (f x p)) ∈ smooth S := by
  have mem : (fun x p => (1 - exp (w x.1 p) + exp (f x p)) / (1 + exp (f x p))) ∈ smooth S := by
    convert sub_mem (one_mem _) (mul_mem (smooth_exp (smooth_const hw) (neg ·.1)) (smooth_comp (neg_mem h) temperate_sigmoid))
    simp [sigmoid]; field_simp; ring
  convert add_mem (smooth_on mem Real.contDiffOn_log fun x p => ⟨(le_div_iff₀ (by positivity)).2 ?_, div_le_one_of_le₀ (by simp [Real.exp_nonneg]) (by positivity)⟩)
    (smooth_comp h temperate_softplus) using 3 with x p
  · dsimp; rw [Real.log_div (add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg x.1 p))) (exp_pos _)).ne' (by positivity), sub_add_cancel, gain]
  · linarith [one_le (le x p), Real.exp_le_one_iff.2 (neg x.1 p)]

theorem smooth_path {f' : I × unitInterval → P → ℝ} (d : ∀ (x : I × unitInterval) p, HasDerivAt (fun t => f (x.1, t) p) (f' x p) x.2) : S.IsPath (fun x p => f (x.1, x.2) p) fun x p => f' x p :=
  let ⟨_, a, b⟩ := h; by simpa only [fun x p => (d x p).unique (b x p)]

theorem smooth_zero : (fun i => f (i, 0)) ∈ S.reals := reals_comap h.choose_spec.1.1.1 (·, 0)

end

theorem reals_exp (h : f ∈ S.reals) (neg : f ≤ 0) : (fun i p => exp (f i p)) ∈ S.reals := smooth_zero (smooth_exp (smooth_const h) (neg ·.1))

theorem reals_gain (h : v ∈ S.reals) (hw : w ∈ S.reals) (neg : w ≤ 0) (le : w ≤ v) : (fun i p => gain (w i p) (v i p)) ∈ S.reals := smooth_zero (smooth_gain (smooth_const h) hw neg (le ·.1))

end FormsAsCovers.Summit.Height.Step
