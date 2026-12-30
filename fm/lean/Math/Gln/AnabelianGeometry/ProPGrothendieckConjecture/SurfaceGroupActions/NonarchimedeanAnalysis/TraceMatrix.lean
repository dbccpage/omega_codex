import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

section
variable {C X E : Type} [NormedField C] [NormedField E] [Algebra C E] {Y : Set X} {ξ : (X → C) → E} {f g : X → C}

theorem boundedOn_const (c : C) : IsNormBoundedOn (fun _ : X => c) Y := ⟨‖c‖, fun _ _ => le_rfl⟩
theorem boundedOn_mono {Y' : Set X} (h : IsNormBoundedOn f Y) (hY : Y' ⊆ Y) : IsNormBoundedOn f Y' := h.imp fun _ hM t ht => hM t (hY ht)
theorem boundedOn_add (hf : IsNormBoundedOn f Y) (hg : IsNormBoundedOn g Y) : IsNormBoundedOn (fun x => f x + g x) Y := by
  obtain ⟨M, hM⟩ := hf; obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, fun t ht => (norm_add_le _ _).trans (add_le_add (hM t ht) (hN t ht))⟩
theorem boundedOn_mul (hf : IsNormBoundedOn f Y) (hg : IsNormBoundedOn g Y) : IsNormBoundedOn (fun x => f x * g x) Y := by
  obtain ⟨M, hM⟩ := hf; obtain ⟨N, hN⟩ := hg
  exact ⟨M * N, fun t ht => (norm_mul_le _ _).trans (mul_le_mul (hM t ht) (hN t ht) (norm_nonneg _) ((norm_nonneg _).trans (hM t ht)))⟩
theorem boundedOn_sum {ι : Type} (s : Finset ι) (F : ι → X → C) (h : ∀ i, IsNormBoundedOn (F i) Y) : IsNormBoundedOn (fun x => ∑ i ∈ s, F i x) Y := by
  induction s using Finset.induction_on with
  | empty => simpa using boundedOn_const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using boundedOn_add (h i) ih
theorem boundedOn_prod {ι : Type} (s : Finset ι) (F : ι → X → C) (h : ∀ i, IsNormBoundedOn (F i) Y) : IsNormBoundedOn (fun x => ∏ i ∈ s, F i x) Y := by
  induction s using Finset.induction_on with
  | empty => simpa using boundedOn_const 1
  | insert i s hi ih => simpa [Finset.prod_insert hi] using boundedOn_mul (h i) ih

theorem pt_map_add_mul_tendsto_norm (h : IsUltrafilterLimitPoint Y ξ) : ∃ (I : Type) (U : Ultrafilter I) (x : I → X), (∀ᶠ i in U, x i ∈ Y) ∧ (∀ c, ξ (fun _ => c) = algebraMap C E c) ∧
    ∀ f g, IsNormBoundedOn f Y → IsNormBoundedOn g Y → ξ (fun x => f x + g x) = ξ f + ξ g ∧ ξ (fun x => f x * g x) = ξ f * ξ g ∧ Tendsto (fun i => ‖f (x i)‖) U (𝓝 ‖ξ f‖) := by
  obtain ⟨I, U, x, χ, ⟨-, h1, h2⟩, hx, hξ⟩ := h
  have b : ∀ f : X → C, IsNormBoundedOn f Y → Bd U (f ∘ x) := fun f ⟨M, hM⟩ => ⟨M, hx.mono fun i hi => hM _ hi⟩
  refine ⟨I, U, x, hx, fun c => by rw [hξ]; exact h1 c, fun f g hf hg => ?_⟩
  simp only [hξ]
  exact h2 _ _ (b f hf) (b g hg)
theorem limit_point_apply_const (h : IsUltrafilterLimitPoint Y ξ) (c : C) : ξ (fun _ => c) = algebraMap C E c := by
  obtain ⟨I, U, x, -, h1, -⟩ := pt_map_add_mul_tendsto_norm h; exact h1 c
theorem limit_point_apply_add (h : IsUltrafilterLimitPoint Y ξ) (hf : IsNormBoundedOn f Y) (hg : IsNormBoundedOn g Y) : ξ (fun x => f x + g x) = ξ f + ξ g := by
  obtain ⟨I, U, x, -, -, h1⟩ := pt_map_add_mul_tendsto_norm h; exact (h1 f g hf hg).1
theorem limit_point_apply_mul (h : IsUltrafilterLimitPoint Y ξ) (hf : IsNormBoundedOn f Y) (hg : IsNormBoundedOn g Y) : ξ (fun x => f x * g x) = ξ f * ξ g := by
  obtain ⟨I, U, x, -, -, h1⟩ := pt_map_add_mul_tendsto_norm h; exact (h1 f g hf hg).2.1
theorem norm_point_le_of_forall_le (h : IsUltrafilterLimitPoint Y ξ) (hg : IsNormBoundedOn g Y) (hfg : ∀ x ∈ Y, ‖f x‖ ≤ ‖g x‖) : ‖ξ f‖ ≤ ‖ξ g‖ := by
  obtain ⟨I, U, x, hx, -, h1⟩ := pt_map_add_mul_tendsto_norm h
  have hf : IsNormBoundedOn f Y := hg.imp fun M hM t ht => (hfg t ht).trans (hM t ht)
  exact le_of_tendsto_of_tendsto (h1 f g hf hg).2.2 (h1 g f hg hf).2.2 (hx.mono fun i hi => hfg _ hi)
theorem pt_norm_le_one (h : IsUltrafilterLimitPoint Y ξ) (hf : ∀ x ∈ Y, ‖f x‖ ≤ 1) : ‖ξ f‖ ≤ 1 := by
  simpa [limit_point_apply_const h] using norm_point_le_of_forall_le (f := f) h (boundedOn_const 1) (by simpa using hf)
theorem pt_congr_of_eqOn (h : IsUltrafilterLimitPoint Y ξ) (hg : IsNormBoundedOn g Y) (hfg : ∀ x ∈ Y, f x = g x) : ξ f = ξ g := by
  have h0 : ∀ x ∈ Y, ‖f x - g x‖ ≤ ‖(0 : C)‖ := fun x hx => by simp [hfg x hx]
  have h1 := norm_point_le_of_forall_le (f := fun x => f x - g x) h (boundedOn_const 0) h0
  rw [limit_point_apply_const h, map_zero, norm_zero, norm_le_zero_iff] at h1
  simpa [h1] using limit_point_apply_add (f := fun x => f x - g x) h ⟨_, h0⟩ hg
theorem pt_exists_one_le_norm {ι : Type} [Finite ι] (h : IsUltrafilterLimitPoint Y ξ) (F : ι → X → C) (hb : ∀ i, IsNormBoundedOn (F i) Y) (hF : ∀ x ∈ Y, ∃ i, 1 ≤ ‖F i x‖) : ∃ i, 1 ≤ ‖ξ (F i)‖ := by
  obtain ⟨I, U, x, hx, -, h1⟩ := pt_map_add_mul_tendsto_norm h
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 (hx.mono fun j hj => hF _ hj)
  exact ⟨i, ge_of_tendsto (h1 _ _ (hb i) (hb i)).2.2 hi⟩
theorem limit_point_apply_sum {ι : Type} (h : IsUltrafilterLimitPoint Y ξ) (s : Finset ι) (F : ι → X → C) (hb : ∀ i, IsNormBoundedOn (F i) Y) : ξ (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, ξ (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using limit_point_apply_const h 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [limit_point_apply_add h (hb i) (boundedOn_sum s F hb), ih]
theorem pt_map_finset_prod {ι : Type} (h : IsUltrafilterLimitPoint Y ξ) (s : Finset ι) (F : ι → X → C) (hb : ∀ i, IsNormBoundedOn (F i) Y) : ξ (fun x => ∏ i ∈ s, F i x) = ∏ i ∈ s, ξ (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using limit_point_apply_const h 1
  | insert i s hi ih => simp only [Finset.prod_insert hi]; rw [limit_point_apply_mul h (hb i) (boundedOn_prod s F hb), ih]
theorem limit_point_map_of_mapsTo {X' : Type} {Y' : Set X'} (h : IsUltrafilterLimitPoint Y ξ) (φ : X → X') (hφ : ∀ x ∈ Y, φ x ∈ Y') : IsUltrafilterLimitPoint Y' fun f : X' → C => ξ fun x => f (φ x) := by
  obtain ⟨I, U, x, χ, h1, hx, hξ⟩ := h
  exact ⟨I, U, φ ∘ x, χ, h1, hx.mono fun i hi => hφ _ hi, fun f => hξ _⟩
theorem pt_mono_of_subset {Y' : Set X} (h : IsUltrafilterLimitPoint Y ξ) (hY : Y ⊆ Y') : IsUltrafilterLimitPoint Y' ξ := limit_point_map_of_mapsTo h id hY
end

section
variable {C X G n : Type} [NormedField C] [Group G] [MulAction G X] [Fintype n] {m : ℕ}
def kernelMatrixLineData (H : Subgroup G) (J : X → Submodule C (n → C)) (Y : Set X) (A : Set (X → C)) (N : X → Matrix (Fin m) n C) : Prop :=
  (∀ i j, IsNormBoundedOn (fun x => N x i j) Y) ∧ (∀ x ∈ Y, (∀ s ∈ H, ∃ c : C, N (s • x) = c • N x) ∧ ∀ v, v ∈ J x ↔ (N x).mulVec v = 0) ∧
    Lim Y A fun _ _ ξ ξ' => ∀ i j k l, ξ (fun x => N x i j) * ξ' (fun x => N x k l) = ξ (fun x => N x k l) * ξ' (fun x => N x i j)
def traceMatrixLinearForm (α : Fin m × n → C) (N : Matrix (Fin m) n C) : C := ∑ p, α p * N p.1 p.2
variable {H : Subgroup G} {J : X → Submodule C (n → C)} {Y : Set X} {A : Set (X → C)} {N : X → Matrix (Fin m) n C} {α : Fin m × n → C}

theorem trcL_smul_eq_mul (c : C) (M : Matrix (Fin m) n C) : traceMatrixLinearForm α (c • M) = c * traceMatrixLinearForm α M := by
  simp [traceMatrixLinearForm, Finset.mul_sum, mul_left_comm]
theorem kernelMatrixLineData_scale (h : kernelMatrixLineData H J Y A N) {Y' : Set X} (hY : Y' ⊆ Y) (ν : X → C) (hb : IsNormBoundedOn ν Y') (h0 : ∀ x ∈ Y', ν x ≠ 0) : kernelMatrixLineData H J Y' A fun x => ν x • N x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i j => boundedOn_mul hb (boundedOn_mono (h1 i j) hY), fun x hx => ⟨fun s hs => ?_, fun v => ?_⟩, fun E _ _ _ _ _ ξ ξ' p p' hA i j k l => ?_⟩
  · obtain ⟨c, hc⟩ := (h2 x (hY hx)).1 s hs
    refine ⟨ν (s • x) * c / ν x, ?_⟩
    simp only [hc, smul_smul]
    rw [div_mul_cancel₀ _ (h0 x hx)]
  · rw [(h2 x (hY hx)).2, Matrix.smul_mulVec, smul_eq_zero, or_iff_right (h0 x hx)]
  · have := h3 E ξ ξ' (pt_mono_of_subset p hY) (pt_mono_of_subset p' hY) hA i j k l
    simp only [Matrix.smul_apply, smul_eq_mul, limit_point_apply_mul p hb (boundedOn_mono (h1 _ _) hY), limit_point_apply_mul p' hb (boundedOn_mono (h1 _ _) hY)]
    linear_combination ξ ν * ξ' ν * this
theorem kernelMatrixLineData_norm (h : IsStableMatrixKernel H J Y A) : ∃ (m : ℕ) (N : X → Matrix (Fin m) n C), kernelMatrixLineData H J Y A N ∧ ∀ x ∈ Y, (∀ p : Fin m × n, ‖N x p.1 p.2‖ ≤ 1) ∧ ∃ p : Fin m × n, 1 ≤ ‖N x p.1 p.2‖ := by
  obtain ⟨m, N, δ, hδ, h1, h2, h3⟩ := h
  have : ∀ x, ∃ μ : C, x ∈ Y → δ ≤ ‖μ‖ ∧ (∀ p : Fin m × n, ‖N x p.1 p.2‖ ≤ ‖μ‖) ∧ ∃ p : Fin m × n, μ = N x p.1 p.2 := fun x => by
    by_cases hx : x ∈ Y
    · obtain ⟨i, j, hij⟩ := (h2 x hx).1
      obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun p : Fin m × n => ‖N x p.1 p.2‖) ⟨(i, j), Finset.mem_univ _⟩
      exact ⟨_, fun _ => ⟨hij.trans (hp (i, j) (Finset.mem_univ _)), fun q => hp q (Finset.mem_univ _), p, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose μ hμ using this
  have h0 : ∀ x ∈ Y, 0 < ‖μ x‖ := fun x hx => hδ.trans_le (hμ x hx).1
  refine ⟨m, _, kernelMatrixLineData_scale ⟨h1, fun x hx => (h2 x hx).2, h3⟩ subset_rfl (fun x => (μ x)⁻¹)
    ⟨δ⁻¹, fun x hx => by rw [norm_inv]; exact inv_anti₀ hδ (hμ x hx).1⟩ (fun x hx => inv_ne_zero (norm_pos_iff.1 (h0 x hx))), fun x hx => ⟨fun p => ?_, ?_⟩⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((hμ x hx).2.1 p) (norm_nonneg _)
  · obtain ⟨p, hp⟩ := (hμ x hx).2.2
    refine ⟨p, ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, ← hp]
    rw [inv_mul_cancel₀ (norm_pos_iff.1 (h0 x hx)), norm_one]
theorem bo_trcL_of_kernelMatrixLineData (h : kernelMatrixLineData H J Y A N) : IsNormBoundedOn (fun x => traceMatrixLinearForm α (N x)) Y := boundedOn_sum _ (fun p x => α p * N x p.1 p.2) fun _ => boundedOn_mul (boundedOn_const _) (h.1 _ _)
theorem lim_trcL_mul_entry_comm (h : kernelMatrixLineData H J Y A N) : Lim Y A fun _ _ ξ ξ' => ∀ i j, ξ (fun x => traceMatrixLinearForm α (N x)) * ξ' (fun x => N x i j) = ξ (fun x => N x i j) * ξ' (fun x => traceMatrixLinearForm α (N x)) := by
  intro E _ _ _ _ _ ξ ξ' p p' hA i j
  have b : ∀ q : Fin m × n, IsNormBoundedOn (fun x => α q * N x q.1 q.2) Y := fun _ => boundedOn_mul (boundedOn_const _) (h.1 _ _)
  simp only [traceMatrixLinearForm]
  rw [limit_point_apply_sum p _ _ b, limit_point_apply_sum p' _ _ b, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [limit_point_apply_mul p (boundedOn_const _) (h.1 _ _), limit_point_apply_mul p' (boundedOn_const _) (h.1 _ _), limit_point_apply_const p, limit_point_apply_const p']
  linear_combination algebraMap C E (α q) * h.2.2 E ξ ξ' p p' hA q.1 q.2 i j
theorem norm_trcL_invariant_and_lim_eq (h : kernelMatrixLineData H J Y A N) (hY : ∀ x ∈ Y, ∀ s : G, s • x ∈ Y) (h1 : ∀ x ∈ Y, (∀ p : Fin m × n, ‖N x p.1 p.2‖ ≤ 1) ∧ ∃ p : Fin m × n, 1 ≤ ‖N x p.1 p.2‖) :
    (∀ x ∈ Y, ∀ s ∈ H, ‖traceMatrixLinearForm α (N (s • x))‖ = ‖traceMatrixLinearForm α (N x)‖) ∧ Lim Y A fun _ _ ξ ξ' => ‖ξ (fun x => traceMatrixLinearForm α (N x))‖ = ‖ξ' (fun x => traceMatrixLinearForm α (N x))‖ := by
  refine ⟨fun x hx s hs => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (h.2.1 x hx).1 s hs
    obtain ⟨a1, p, a2⟩ := h1 x hx
    obtain ⟨b1, q, b2⟩ := h1 _ (hY x hx s)
    have b3 := b1 p
    have a3 := a1 q
    simp only [hc, Matrix.smul_apply, smul_eq_mul, norm_mul] at b2 b3
    have : ‖c‖ = 1 := by apply le_antisymm <;> nlinarith [norm_nonneg c]
    rw [hc, trcL_smul_eq_mul, norm_mul, this, one_mul]
  · have : Lim Y A fun _ _ ξ ξ' => ‖ξ (fun x => traceMatrixLinearForm α (N x))‖ ≤ ‖ξ' (fun x => traceMatrixLinearForm α (N x))‖ := by
      intro E _ _ _ _ _ ξ ξ' p p' hA
      obtain ⟨q, hq⟩ := pt_exists_one_le_norm p' (fun (q : Fin m × n) x => N x q.1 q.2) (fun _ => h.1 _ _) fun x hx => (h1 x hx).2
      have e := congrArg norm (lim_trcL_mul_entry_comm (α := α) h E ξ ξ' p p' hA q.1 q.2)
      have := pt_norm_le_one (f := fun x => N x q.1 q.2) p fun x hx => (h1 x hx).1 q
      simp only [norm_mul] at e
      nlinarith [norm_nonneg (ξ fun x => traceMatrixLinearForm α (N x)), norm_nonneg (ξ' fun x => traceMatrixLinearForm α (N x))]
    intro E _ _ _ _ _ ξ ξ' p p' hA
    exact le_antisymm (this E ξ ξ' p p' hA) (this E ξ' ξ p' p fun f hf => (hA f hf).symm)
def boundedInvariantWithLimit (H : Subgroup G) (Y : Set X) (A : Set (X → C)) (F : X → C) : Prop :=
  IsNormBoundedOn F Y ∧ (∀ x ∈ Y, ∀ s ∈ H, F (s • x) = F x) ∧ Lim Y A fun _ _ ξ ξ' => ξ F = ξ' F
theorem boundedInvariantWithLimit_mul {f g : X → C} (hf : boundedInvariantWithLimit H Y A f) (hg : boundedInvariantWithLimit H Y A g) : boundedInvariantWithLimit H Y A fun x => f x * g x :=
  ⟨boundedOn_mul hf.1 hg.1, fun x hx s hs => by simp only [hf.2.1 x hx s hs, hg.2.1 x hx s hs], fun E _ _ _ _ _ ξ ξ' p p' hA => by
    simp only [limit_point_apply_mul p hf.1 hg.1, limit_point_apply_mul p' hf.1 hg.1]; rw [hf.2.2 E ξ ξ' p p' hA, hg.2.2 E ξ ξ' p p' hA]⟩
theorem boundedInvariantWithLimit_pow {f : X → C} (hf : boundedInvariantWithLimit H Y A f) (k : ℕ) : boundedInvariantWithLimit H Y A fun x => f x ^ k := by
  induction k with
  | zero => exact ⟨by simpa using boundedOn_const 1, by simp, fun E _ _ _ _ _ ξ ξ' p p' hA => by simp [limit_point_apply_const p, limit_point_apply_const p']⟩
  | succ k ih => simpa only [pow_succ] using boundedInvariantWithLimit_mul ih hf
theorem kernelMatrixLineData_one (h : kernelMatrixLineData H J Y A N) {Y' : Set X} (hY' : Y' ⊆ Y) (hY : ∀ x ∈ Y', ∀ s : G, s • x ∈ Y') (h1 : ∀ x ∈ Y', 1 / 2 ≤ ‖traceMatrixLinearForm α (N x)‖) :
    ∃ M : X → Matrix (Fin m) n C, (∀ i j, boundedInvariantWithLimit H Y' A fun x => M x i j) ∧ ∀ x ∈ Y', ∀ v, v ∈ J x ↔ (M x).mulVec v = 0 := by
  have h0 : ∀ x ∈ Y', traceMatrixLinearForm α (N x) ≠ 0 := fun x hx => norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (h1 x hx))
  have hM := kernelMatrixLineData_scale h hY' (fun x => (traceMatrixLinearForm α (N x))⁻¹) ⟨(1 / 2)⁻¹, fun x hx => by rw [norm_inv]; exact inv_anti₀ (by norm_num) (h1 x hx)⟩ fun x hx => inv_ne_zero (h0 x hx)
  set M := fun x => (traceMatrixLinearForm α (N x))⁻¹ • N x
  have h2 : ∀ x ∈ Y', traceMatrixLinearForm α (M x) = 1 := fun x hx => by rw [trcL_smul_eq_mul, inv_mul_cancel₀ (h0 x hx)]
  refine ⟨M, fun i j => ⟨hM.1 i j, fun x hx s hs => ?_, fun E _ _ _ _ _ ξ ξ' p p' hA => ?_⟩, fun x hx => (hM.2.1 x hx).2⟩
  · obtain ⟨c, hc⟩ := (hM.2.1 x hx).1 s hs
    have := h2 _ (hY x hx s)
    rw [hc, trcL_smul_eq_mul, h2 x hx, mul_one] at this
    simp only [hc, this, one_smul]
  · have e := lim_trcL_mul_entry_comm (α := α) hM E ξ ξ' p p' hA i j
    rw [pt_congr_of_eqOn p (boundedOn_const 1) h2, pt_congr_of_eqOn p' (boundedOn_const 1) h2, limit_point_apply_const p, limit_point_apply_const p', map_one, one_mul, mul_one] at e
    exact e.symm
end
end ProPGrothendieck.SurfaceActionLimitTower.A
