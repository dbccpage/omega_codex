import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.NearlyConstantFunctions

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Polar Filter Topology Matrix
open FormsAsCovers.Infinity.Norm (Two)
open scoped ContDiff

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E → V} {x : E} {a b : ℝ}

structure Mild (f : E → V) (x : E) (a : ℝ) : Prop where
  smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y
  two : Two f x a

theorem exists_smooth [FiniteDimensional ℝ E] (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : ∃ g, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  let χ : ContDiffBump x := ⟨_, _, half_pos p, half_lt_self p⟩
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_, χ.eventuallyEq_one.mono fun y e => by simp [e]⟩
  by_cases m : y ∈ tsupport χ
  · exact χ.contDiffAt.smul (h (χ.tsupport_eq.le m))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun _ e => by simp [e])

namespace Mild

theorem nonneg (h : Mild f x a) : 0 ≤ a := (norm_nonneg _).trans (h.2 2 le_rfl)

theorem mono (h : Mild f x a) (l : a ≤ b) : Mild f x b := ⟨h.1, fun i m => (h.2 i m).trans l⟩

theorem congr (h : Mild f x a) (e : g =ᶠ[𝓝 x] f) : Mild g x a :=
  ⟨(h.1.and e.eventuallyEq_nhds).mono fun _ k => k.1.congr_of_eventuallyEq k.2, h.2.congr e⟩

theorem of (s : ContDiff ℝ ∞ f) (t : Two f x a) : Mild f x a := ⟨.of_forall fun _ => s.contDiffAt, t⟩

theorem zero (e : f =ᶠ[𝓝 x] 0) (p : 0 ≤ a) : Mild f x a := (of (f := fun _ => 0) contDiff_const fun _ _ => by simpa).congr e

theorem affine (A : E →L[ℝ] V) (v : V) (l : ‖A‖ ≤ a) (k : ‖A x + v‖ ≤ a) : Mild (fun y => A y + v) x a := of (by fun_prop) fun i m => by
  have e : fderiv ℝ (fun y => A y + v) = fun _ => A := funext fun _ => (A.hasFDerivAt.add_const v).fderiv
  interval_cases i
  · simpa
  all_goals rw [← norm_iteratedFDeriv_fderiv, e]
  · simpa
  · simpa using (norm_nonneg _).trans l

theorem linear (A : E →L[ℝ] V) (one : 1 ≤ b) (p : 0 ≤ a) (l : ∀ y, ‖A y‖ ≤ a * ‖y‖) (k : ‖x‖ ≤ b) : Mild A x (a * b) :=
  (affine A 0 ((A.opNorm_le_bound p l).trans (le_mul_of_one_le_right p one)) (by grw [add_zero, l, k])).congr (by simp)

variable [FiniteDimensional ℝ E]

theorem add (h : Mild f x a) (k : Mild g x b) : Mild (fun y => f y + g y) x (a + b) := by
  obtain ⟨⟨f', s, e⟩, g', t, d⟩ := And.intro (exists_smooth h.1) (exists_smooth k.1)
  refine (of (f := f' + g') (s.add t) fun i m => ?_).congr (e.add d)
  rw [iteratedFDeriv_add (s.of_le (mod_cast le_top)) (t.of_le (mod_cast le_top))]
  exact norm_add_le_of_le (h.2.congr e.symm i m) (k.2.congr d.symm i m)

theorem sub (h : Mild f x a) (k : Mild g x b) : Mild (fun y => f y - g y) x (a + b) :=
  (h.add (g := -g) ⟨k.1.mono fun _ s => s.neg, fun i m => by simpa [iteratedFDeriv_neg] using k.2 i m⟩).congr (by simp [sub_eq_add_neg])

theorem sum {f : ℕ → E → V} {k : ℕ} (h : ∀ i < k, Mild (f i) x a) : Mild (fun y => ∑ i ∈ .range k, f i y) x (k * a) := by
  induction k with
  | zero => exact zero .rfl (by simp)
  | succ k ih => simpa [Finset.sum_range_succ, add_mul] using (ih fun i l => h i (by omega)).add (h k (by omega))

theorem mul {f g : E → ℝ} (h : Mild f x a) (k : Mild g x b) : Mild (fun y => f y * g y) x (4 * (a * b)) := by
  obtain ⟨⟨f', s, e⟩, g', t, d⟩ := And.intro (exists_smooth h.1) (exists_smooth k.1)
  refine (of (s.mul t) fun i m => (norm_iteratedFDeriv_mul_le s t x (mod_cast le_top)).trans ?_).congr (e.mul d)
  have := h.nonneg; have := k.nonneg
  trans ∑ j ∈ .range (i + 1), (i.choose j : ℝ) * a * b
  · gcongr with j l
    exacts [h.2.congr e.symm j (by grind), k.2.congr d.symm _ (by omega)]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  gcongr; interval_cases i <;> norm_num

theorem comp [FiniteDimensional ℝ V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} (k : Mild f x b) (h : Mild g (f x) a)
    (one : 1 ≤ b) : Mild (fun y => g (f y)) x (2 * a * b ^ 2) := by
  obtain ⟨⟨g', s, e⟩, f', t, d⟩ := And.intro (exists_smooth h.1) (exists_smooth k.1)
  have := h.nonneg
  refine (of (s.comp t) fun i m => (norm_iteratedFDeriv_comp_le s t (mod_cast le_top) x (C := a) (D := b)
    (fun j l => d.self_of_nhds ▸ h.2.congr e.symm j (l.trans m))
    fun j p l => (k.2.congr d.symm j (l.trans m)).trans (le_self_pow₀ one (by omega))).trans ?_).congr
      ((e.comp_tendsto k.1.self_of_nhds.continuousAt).trans (d.fun_comp g'))
  gcongr; interval_cases i <;> norm_num

end Mild

theorem exists_mild (s : ContDiff ℝ ∞ f) (c : HasCompactSupport f) : ∃ K ≥ 1, ∀ x, Mild f x K := by
  obtain ⟨K, -, h⟩ := c.exists_bound_iteratedFDeriv s 2
  exact ⟨max 1 K, le_max_left .., fun x => .of s fun i m => le_max_of_le_right (h i m x)⟩

theorem exists_power (h : f.HasTemperateGrowth) : ∃ C : ℕ, ∀ B ≥ 2, ∀ x, ‖x‖ ≤ B → Mild f x (B ^ C) := by
  obtain ⟨k, K, p, l⟩ := h.norm_iteratedFDeriv_le_uniform 2
  obtain ⟨C, big⟩ := pol fun B => K * (1 + B) ^ k
  exact ⟨C, fun B two x le => .of h.1 fun i m => by grw [l i m x, le, big B two]⟩

variable {n : ℕ} {h γ : Matrix (Fin n) (Fin n) ℂ} {B : ℝ}

structure Sized (B : ℝ) (h : Matrix (Fin n) (Fin n) ℂ) : Prop where
  unit : IsUnit h.det
  le (i k) : ‖h i k‖ ≤ B
  ge (i k) : ‖h⁻¹ i k‖ ≤ B

theorem Sized.mono (s : Sized a h) (l : a ≤ b) : Sized b h := ⟨s.1, fun i k => (s.2 i k).trans l, fun i k => (s.3 i k).trans l⟩

theorem Sized.inv (s : Sized a h) : Sized a h⁻¹ := ⟨isUnit_nonsing_inv_det _ s.1, s.3, by rw [nonsing_inv_nonsing_inv _ s.1]; exact s.2⟩

theorem Sized.mul (s : Sized a h) (t : Sized b γ) : Sized (n * (a * b)) (h * γ) :=
  ⟨det_mul h γ ▸ s.1.mul t.1, norm_mul_entry s.2 t.2, by rw [Matrix.mul_inv_rev, mul_comm a]; exact norm_mul_entry t.3 s.3⟩

theorem exists_sized (u : IsUnit h.det) : ∃ B ≥ 2, Sized B h := by
  have k (A : Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ R in atTop, ∀ i j, ‖A i j‖ ≤ R := eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_ge_atTop _
  exact ((eventually_ge_atTop 2).and (((k h).and (k h⁻¹)).mono fun _ k => Sized.mk u k.1 k.2)).exists

theorem norm_matrix [NeZero n] {g : Fin n → Fin n → ℂ} : ‖g‖ ≤ B ↔ ∀ i k, ‖g i k‖ ≤ B := by simp only [pi_norm_le_iff_of_nonempty]

theorem move_fst (x : Point n) : of (move h γ x).1 = h * of x.1 * γ := rfl

theorem mild_move [NeZero n] {x : Point n} (one : 1 ≤ B) (s : ∀ i k, ‖h i k‖ ≤ B) (t : ∀ i k, ‖γ i k‖ ≤ B) (l : ‖x‖ ≤ B) :
    Mild (move h γ) x ((n * B) ^ 2 * B) := by
  refine Mild.linear ((moveContinuousLinearMap₂ h γ).restrictScalars ℝ) one (by positivity) (fun y => ?_) l
  have k : n * B * ‖y‖ ≤ (n * B) ^ 2 * ‖y‖ := by gcongr; exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast NeZero.one_le) one) (by simp)
  obtain ⟨a, b, c⟩ := norm_point y
  exact norm_prod_le_iff.2 ⟨norm_matrix.2 fun i k => (norm_mul_entry (norm_mul_entry (γ := of y.1) s (norm_matrix.1 a)) t i k).trans (by linarith),
    norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonempty _).2 fun i => (Norm.norm_dot (s i) ((pi_norm_le_iff_of_nonempty _).1 b)).trans (by linarith),
      (pi_norm_le_iff_of_nonempty _).2 fun i => (Norm.norm_dot ((pi_norm_le_iff_of_nonempty _).1 c) (t · i)).trans (by linarith)⟩⟩

theorem temperate_pi {ι : Type} [Fintype ι] [DecidableEq ι] {f : E → ι → V} (h : ∀ i, (f · i).HasTemperateGrowth) : f.HasTemperateGrowth := by
  convert Function.HasTemperateGrowth.sum (s := .univ) fun i _ => (ContinuousLinearMap.single ℝ (fun _ : ι => V) i).hasTemperateGrowth.comp (h i)
  simp [Finset.univ_sum_single]

theorem temperate_invar : (fun x : Point n => (invar x).2).HasTemperateGrowth := by
  have u (a) : (fun x : Point n => outerProductEntry x a).HasTemperateGrowth := (entry a.1).hasTemperateGrowth.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) a.2 ∘L .snd ℝ (Fin n → ℂ) (Fin n → ℂ) ∘L .snd .. : Point n →L[ℝ] ℂ).hasTemperateGrowth
  exact temperate_pi fun a => temperate_pi fun b => (u a).mul (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp (u b))

end FormsAsCovers.Infinity.Exact
