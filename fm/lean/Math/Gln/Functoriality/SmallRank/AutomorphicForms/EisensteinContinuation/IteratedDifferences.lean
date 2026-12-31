import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
open MeasureTheory Filter Topology
noncomputable section
namespace EisensteinContinuation.K
def IteratedDifference₅ {α : Type} : List (α → α) → (α → ℂ) → α → ℂ
  | [], f => f
  | s :: l, f => fun x => IteratedDifference₅ l f (s x) - IteratedDifference₅ l f x
theorem iteratedDifference_eq_of_forall2 {α β : Type} {f : α → ℂ} {g : β → ℂ} (P : ℕ → α → β → Prop) (j : ℕ)
    (mono : ∀ k x y, P k x y → P (k + 1) x y) (hf : ∀ k x y, k ≤ j → P k x y → f x = g y)
    {l : List (α → α)} {l' : List (β → β)}
    (h : List.Forall₂ (fun s t => ∀ k x y, P k x y → P (k + 1) (s x) (t y)) l l') :
    ∀ k x y, k + l.length ≤ j → P k x y → IteratedDifference₅ l f x = IteratedDifference₅ l' g y := by
  induction h with
  | nil => intro k x y hk hP; exact hf k x y (by simpa using hk) hP
  | cons a _ ih =>
    intro k x y hk hP
    simp only [List.length_cons] at hk
    simp only [IteratedDifference₅]
    rw [ih (k + 1) _ _ (by omega) (a k x y hP), ih (k + 1) _ _ (by omega) (mono k x y hP)]
theorem iteratedDifference_sub_const {α : Type} (c : ℂ) (f : α → ℂ) (l : List (α → α)) (hl : l ≠ []) (x) :
    IteratedDifference₅ l (fun x => f x - c) x = IteratedDifference₅ l f x := by
  induction l generalizing x with
  | nil => exact absurd rfl hl
  | cons s l ih =>
    by_cases h : l = []
    · subst h; simp [IteratedDifference₅]
    · simp only [IteratedDifference₅, ih h]
theorem iteratedDifference_mul_const {α : Type} (c : ℂ) (f : α → ℂ) (l : List (α → α)) (x) :
    IteratedDifference₅ l (fun x => f x * c) x = IteratedDifference₅ l f x * c := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => simp only [IteratedDifference₅, ih, sub_mul]
theorem iteratedDifference_zero₃ {α : Type} (l : List (α → α)) (x) : IteratedDifference₅ l (fun _ => 0) x = 0 := by
  simpa using iteratedDifference_mul_const 0 (fun _ => 0) l x
theorem iteratedDifference_append_singleton₂ {α : Type} (s : α → α) (f : α → ℂ) (l : List (α → α)) (x) :
    IteratedDifference₅ (l ++ [s]) f x = IteratedDifference₅ l (fun x => f (s x) - f x) x := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih => simp only [List.cons_append, IteratedDifference₅, ih]
theorem iteratedDifference_integral {α Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k : α → Ω → ℂ}
    (hk : ∀ x, Integrable (k x) μ) (l : List (α → α)) (x : α) :
    Integrable (fun z => IteratedDifference₅ l (k · z) x) μ ∧ IteratedDifference₅ l (fun x => ∫ z, k x z ∂μ) x = ∫ z, IteratedDifference₅ l (k · z) x ∂μ := by
  induction l generalizing x with
  | nil => exact ⟨hk x, rfl⟩
  | cons s l ih =>
    simp only [IteratedDifference₅]
    exact ⟨(ih _).1.sub (ih _).1, by rw [(ih _).2, (ih _).2, integral_sub (ih _).1 (ih _).1]⟩
theorem mean_zero {N : Type} [Group N] [MeasurableSpace N] {ν : Measure N} {E S : Set N} (hE : ν E = 1)
    (𝒜 : (N → ℂ) → Prop) (h0 : ∀ f, 𝒜 f → IntegrableOn f E ν ∧ ∫ u in E, f u ∂ν = 0)
    (hS : ∀ u ∈ E, ∃ Y ∈ S, ∀ f, 𝒜 f → f u = f Y)
    (hd : ∀ f, 𝒜 f → ∀ Y ∈ S, 𝒜 fun u => f (u * Y) - f u) (M : ℝ) (j : ℕ) :
    ∀ f, 𝒜 f → (∀ l : List N, l.length = j → (∀ Y ∈ l, Y ∈ S) →
      ‖IteratedDifference₅ (l.map fun Y u => u * Y) f 1‖ ≤ M) → ‖f 1‖ ≤ M := by
  induction j with
  | zero => intro f _ h; exact h [] rfl (by simp)
  | succ j ih =>
    intro f hf h
    have h1 : ∀ Y ∈ S, ‖f (1 * Y) - f 1‖ ≤ M := fun Y hY => ih _ (hd f hf Y hY) fun l hl hlS => by
      have := h (l ++ [Y]) (by simp [hl]) (by
        intro Z hZ; rcases List.mem_append.1 hZ with h | h
        exacts [hlS Z h, List.mem_singleton.1 h ▸ hY])
      rwa [List.map_append, List.map_singleton, iteratedDifference_append_singleton₂] at this
    have hfin : ν E < ⊤ := by simp [hE]
    have h2 := norm_setIntegral_le_of_norm_le_const (f := fun u => f u - f 1) (C := M) hfin fun u hu => by
      obtain ⟨Y, hY, e⟩ := hS u hu
      simpa [e f hf] using h1 Y hY
    rw [integral_sub (h0 f hf).1 (integrableOn_const hfin.ne), (h0 f hf).2] at h2
    simpa [Measure.real, hE] using h2
section calc_
def st {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (T : M →L[ℝ] M) : M → M := fun m => m + T m
theorem fderiv_iteratedDifference {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {φ : M → ℂ}
    (h : ContDiff ℝ (⊤ : ℕ∞) φ) (l : List (M →L[ℝ] M)) : Differentiable ℝ (IteratedDifference₅ (l.map st) φ) ∧
    ∀ m v, fderiv ℝ (IteratedDifference₅ (l.map st) φ) m v =
      IteratedDifference₅ ((l.map fun T => T.prodMap T).map st) (fun p => fderiv ℝ φ p.1 p.2) (m, v) := by
  induction l with
  | nil => exact ⟨h.differentiable (by simp), fun _ _ => rfl⟩
  | cons T l ih =>
    have a : ∀ m, HasFDerivAt (fun x => IteratedDifference₅ (l.map st) φ (st T x) - IteratedDifference₅ (l.map st) φ x)
        ((fderiv ℝ (IteratedDifference₅ (l.map st) φ) (st T m)).comp (ContinuousLinearMap.id ℝ M + T) -
          fderiv ℝ (IteratedDifference₅ (l.map st) φ) m) m := fun m =>
      ((ih.1 _).hasFDerivAt.comp m ((hasFDerivAt_id m).add T.hasFDerivAt)).sub (ih.1 m).hasFDerivAt
    refine ⟨fun m => (a m).differentiableAt, fun m v => ?_⟩
    simp only [List.map_cons, IteratedDifference₅]
    rw [(a m).fderiv]
    exact congrArg₂ (· - ·) (ih.2 (st T m) (v + T v)) (ih.2 m v)
theorem norm_iteratedDifference_le_mul_pow (j : ℕ) : ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (φ : M → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (l : List (M →L[ℝ] M)) (m : M),
      0 ≤ ε → ε ≤ 1 → l.length = j → (∀ T ∈ l, ‖T‖ ≤ ε) → ‖m‖ ≤ R → ‖IteratedDifference₅ (l.map st) φ m‖ ≤ C * ε ^ j := by
  induction j with
  | zero =>
    intro M _ _ _ φ h R
    have := FiniteDimensional.proper_real M
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : M) R).exists_bound_of_continuousOn h.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun ε l x _ _ hl _ hx => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hl
    simpa [IteratedDifference₅] using Or.inl (hC x (by simpa using hx))
  | succ j ih =>
    intro M _ _ _ φ h R
    obtain ⟨C, hC0, hC⟩ := ih (M × M) (fun p => fderiv ℝ φ p.1 p.2)
      (((h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_fst).clm_apply contDiff_snd) (max (2 * R) 1)
    refine ⟨C * |R|, by positivity, fun ε l x h0 hε hl hY hx => ?_⟩
    obtain ⟨T, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hT : ‖T x‖ ≤ ε * R := (T.le_opNorm x).trans (mul_le_mul (hY T (by simp)) hx (norm_nonneg _) h0)
    have hR : 0 ≤ R := (norm_nonneg _).trans hx
    have := (convex_closedBall (0 : M) (2 * R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := IteratedDifference₅ (l.map st) φ) (C := C * ε ^ j) (x := x) (y := st T x)
      (fun y _ => (fderiv_iteratedDifference h l).1 y)
      (fun y hy => ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => by
        rw [(fderiv_iteratedDifference h l).2]
        refine hC ε _ _ h0 hε (by simpa using hl) (fun S hS => ?_)
          (max_le_max (by simpa using hy) hv.le)
        obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hS
        have hU' := hY U (by simp [hU])
        refine ContinuousLinearMap.opNorm_le_bound _ h0 fun p => max_le ?_ ?_
        · exact (U.le_opNorm _).trans (mul_le_mul hU' (norm_fst_le p) (norm_nonneg _) h0)
        · exact (U.le_opNorm _).trans (mul_le_mul hU' (norm_snd_le p) (norm_nonneg _) h0))
      (by simp; linarith) (by
        simp only [st, mem_closedBall_zero_iff]; nlinarith [norm_add_le x (T x)])
    simp only [List.map_cons, IteratedDifference₅]
    refine this.trans ?_
    rw [st, add_sub_cancel_left, abs_of_nonneg hR, pow_succ]
    exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (by ring)
end calc_
theorem small_prod {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (j : ℕ) :
    ∀ W ∈ 𝓝 (1 : H), ∃ V ∈ 𝓝 (1 : H), ∃ P : ℕ → Set H, 1 ∈ P 0 ∧ (∀ k, P k ⊆ P (k + 1)) ∧
      (∀ k, ∀ x ∈ P k, ∀ y ∈ V, x * y ∈ P (k + 1)) ∧ ∀ k ≤ j, P k ⊆ W := by
  have key : ∀ W ∈ 𝓝 (1 : H), ∃ V ∈ 𝓝 (1 : H), ∀ l : List H, l.length ≤ j → (∀ y ∈ l, y ∈ V) → l.prod ∈ W := by
    induction j with
    | zero => intro W hW; exact ⟨W, hW, fun l hl _ => by
        rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; exact mem_of_mem_nhds hW⟩
    | succ j ih =>
      intro W hW
      obtain ⟨U, hU, h⟩ := exists_nhds_one_split hW
      obtain ⟨V, hV, h'⟩ := ih U hU
      refine ⟨U ∩ V, inter_mem hU hV, fun l hl hm => ?_⟩
      cases l with
      | nil => exact mem_of_mem_nhds hW
      | cons a l => exact h _ (hm a (by simp)).1 _ (h' l (by simpa using hl) fun y hy => (hm y (by simp [hy])).2)
  intro W hW
  obtain ⟨V, hV, h⟩ := key W hW
  refine ⟨V, hV, fun k => {x | ∃ l : List H, l.length ≤ k ∧ (∀ y ∈ l, y ∈ V) ∧ l.prod = x},
    ⟨[], le_rfl, by simp, rfl⟩, fun k x ⟨l, a, b, c⟩ => ⟨l, by omega, b, c⟩,
    fun k x ⟨l, a, b, c⟩ y hy => ⟨l ++ [y], by simpa using a, fun z hz => ?_, by simp [c]⟩,
    fun k hk x ⟨l, a, b, c⟩ => c ▸ h l (a.trans hk) b⟩
  rcases List.mem_append.1 hz with h | h
  exacts [b z h, List.mem_singleton.1 h ▸ hy]
end EisensteinContinuation.K
