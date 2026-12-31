import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.IteratedDifferences
noncomputable section
namespace ArtinSoluble.X.Fr.Bd
open Filter Topology Set EisensteinContinuation.K
open scoped ContDiff
variable {I P E E' U V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def Unif (F : I → E → V) : Prop := (∀ i, ContDiff ℝ ∞ (F i)) ∧ ∀ R j, ∃ C, ∀ i a, ‖a‖ ≤ R → ‖iteratedFDeriv ℝ j (F i) a‖ ≤ C

theorem mul_le {a b c d : ℝ} (h : a ≤ c) (h' : b ≤ d) (p : 0 ≤ a := by positivity) (q : 0 ≤ b := by positivity) : a * b ≤ c * d :=
  mul_le_mul h h' q (p.trans h)

theorem Unif.comp {F : I → E → V} (h : Unif F) (i : P → I) (T : P → E' →L[ℝ] E) {K} (hT : ∀ p, ‖T p‖ ≤ K) :
    Unif fun p => F (i p) ∘ T p := by
  refine ⟨fun p => (h.1 _).comp (T p).contDiff, fun R j => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (K * R) j
  refine ⟨C * K ^ j, fun p a ha => ?_⟩
  rw [(T p).iteratedFDeriv_comp_right (h.1 _) a (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (mul_le (hC _ _ ((T p).le_of_opNorm_le_of_le (hT p) ha)) ?_)
  grw [Fin.prod_const, hT]

theorem Unif.deriv {F : I → E → V} (h : Unif F) : Unif fun i => fderiv ℝ (F i) :=
  ⟨fun i => (h.1 i).fderiv_right (by simp), fun R j => by simpa only [norm_iteratedFDeriv_fderiv] using h.2 R (j + 1)⟩

theorem Unif.bilin {F : I → E → U} {G : I → E → V} (h : Unif F) (h' : Unif G) (B : U →L[ℝ] V →L[ℝ] W) :
    Unif fun i a => B (F i a) (G i a) := by
  refine ⟨fun i => (B.contDiff.comp (h.1 i)).clm_apply (h'.1 i), fun R j => ?_⟩
  choose C hC using h.2 R
  choose D hD using h'.2 R
  exact ⟨‖B‖ * ∑ k ∈ .range (j + 1), j.choose k * C k * D (j - k), fun i a ha =>
    (B.norm_iteratedFDeriv_le_of_bilinear (h.1 i) (h'.1 i) a (mod_cast le_top)).trans
      (mul_le le_rfl (Finset.sum_le_sum fun k _ => mul_le (mul_le le_rfl (hC _ i a ha)) (hD _ i a ha)))⟩

theorem iteratedDifference_hasDerivAt {f : ℝ → I → ℂ} {f' t} (h : ∀ a, HasDerivAt (f · a) (f' a) t) :
    ∀ l a, HasDerivAt (fun t => IteratedDifference₅ l (f t) a) (IteratedDifference₅ l f' a) t
  | [], a => h a
  | _ :: l, _ => (iteratedDifference_hasDerivAt h l _).sub (iteratedDifference_hasDerivAt h l _)

theorem iteratedDifference_hasSum {f : P → I → ℂ} {g} (h : ∀ a, HasSum (f · a) (g a)) : ∀ l a, HasSum (fun p => IteratedDifference₅ l (f p) a) (IteratedDifference₅ l g a)
  | [], a => h a
  | _ :: l, _ => (iteratedDifference_hasSum h l _).sub (iteratedDifference_hasSum h l _)

theorem iteratedDifference_congr₂ (T : P → E →L[ℝ] E) {K} (hT : ∀ p, ‖T p‖ ≤ K) {e : E} {S} (hS : S ∈ 𝓝 e) (J : ℕ) : ∃ δ > 0, ∀ ε ∈ Icc 0 δ,
    ∀ a ∈ Metric.closedBall e δ, ∀ (l : List P) f g, l.length = J → EqOn f g S →
      IteratedDifference₅ (l.map fun p a => a + ε • T p a) f a = IteratedDifference₅ (l.map fun p a => a + ε • T p a) g a := by
  induction J with
  | zero =>
    obtain ⟨δ, p, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hS
    exact ⟨δ, p, fun _ _ a ha l f g hl e => List.length_eq_zero_iff.1 hl ▸ e (h ha)⟩
  | succ J ih =>
    obtain ⟨δ, p, h⟩ := ih
    obtain ⟨η, q, lt⟩ := exists_pos_mul_lt p (1 + |K| * (‖e‖ + δ))
    have le : η ≤ δ := by linarith [show 0 ≤ |K| * (‖e‖ + δ) * η by positivity]
    refine ⟨η, q, fun ε hε a ha l f g hl eq => ?_⟩
    obtain ⟨p, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have ha' := Metric.closedBall_subset_closedBall le ha
    replace h := fun a ha => h ε ⟨hε.1, hε.2.trans le⟩ a ha l f g (by simpa using hl) eq
    refine congrArg₂ (· - ·) (h _ ((dist_triangle _ a e).trans ?_)) (h a ha')
    have := mul_le hε.2 ((T p).le_of_opNorm_le_of_le ((hT p).trans (le_abs_self K)) (norm_le_of_mem_closedBall ha')) hε.1
    rw [dist_self_add_left, norm_smul_of_nonneg hε.1]
    linarith [Metric.mem_closedBall.1 ha]

variable [FiniteDimensional ℝ E]

theorem Unif.const {f : E → V} (h : ContDiff ℝ ∞ f) : Unif fun _ : I => f := ⟨fun _ => h, fun R j =>
  ((isCompact_closedBall 0 R).exists_bound_of_continuousOn (h.continuous_iteratedFDeriv (m := j) (mod_cast le_top)).continuousOn).imp
    fun _ h _ a ha => h a (by simpa)⟩

theorem Unif.gd {F : I → E → ℂ} (h : Unif F) (T : P → E →L[ℝ] E) {K} (hT : ∀ p, ‖T p‖ ≤ K) (e : E) (J : ℕ) :
    ∃ C, ∀ i, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ l : List P, l.length = J → ‖IteratedDifference₅ (l.map fun p a => a + ε • T p a) (F i) e‖ ≤ C * ε ^ J := by
  induction J generalizing I with
  | zero => exact (h.2 ‖e‖ 0).imp fun C h i _ _ l hl => by simpa [List.length_eq_zero_iff.1 hl, IteratedDifference₅] using h i e
  | succ J ih =>
    refine (ih ((h.deriv.comp (P := I × P × Icc (0 : ℝ) 1) (·.1) (fun p => 1 + p.2.2.1 • T p.2.1) fun p => norm_add_le_of_le le_rfl
      ((norm_smul_of_nonneg p.2.2.2.1 _).trans_le (mul_le p.2.2.2.2 (hT _) p.2.2.2.1))).bilin
      ((Unif.const contDiff_id).comp id (fun p => T p.2.1) fun _ => hT _) (.id ℝ _))).imp fun C hC i ε hε l hl => ?_
    obtain rfl | ⟨l, p, rfl⟩ := l.eq_nil_or_concat'
    · cases hl
    have sub (f g : E → ℂ) (l a) : IteratedDifference₅ l (fun a => f a - g a) a = IteratedDifference₅ l f a - IteratedDifference₅ l g a := by
      induction l generalizing a with
      | nil => rfl
      | cons s l ih => simp only [IteratedDifference₅, ih]; ring
    have d (t : ℝ) (a) : HasDerivAt (fun t : ℝ => F i (a + t • T p a)) (fderiv ℝ (F i) (a + t • T p a) (T p a)) t :=
      ((h.1 i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const (T p a))
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun t _ => (iteratedDifference_hasDerivAt (d t) (l.map fun p a => a + ε • T p a) e).hasDerivWithinAt)
      (fun t ht => hC (i, p, ⟨t, ht.1, ht.2.le⟩) ε hε l (by simpa using hl)) ε hε
    simpa [iteratedDifference_append_singleton₂, sub, pow_succ, mul_assoc] using this

def UnifAt (F : I → E → ℂ) (e : E) : Prop := ∃ G : I → E → ℂ, Unif G ∧ ∀ᶠ a in 𝓝 e, ∀ i, F i a = G i a

theorem UnifAt.of {F : I → E → ℂ} {e S} (hS : S ∈ 𝓝 e) (sm : ∀ i, ∀ a ∈ S, ContDiffAt ℝ ∞ (F i) a)
    (bd : ∀ j, ∃ C, ∀ i, ∀ a ∈ S, ‖iteratedFDeriv ℝ j (F i) a‖ ≤ C) : UnifAt F e := by
  obtain ⟨O, le, o, m⟩ := mem_nhds_iff.1 hS
  obtain ⟨δ, p, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (o.mem_nhds m)
  let χ : ContDiffBump e := ⟨δ / 2, δ, half_pos p, half_lt_self p⟩
  have off (i) {a} (h : a ∉ O) : (fun a => χ a • F i a) =ᶠ[𝓝 a] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 fun m => h (hδ (χ.tsupport_eq.le m))).mono fun a e => by simp [e]
  refine ⟨fun i a => χ a • F i a, ⟨fun i => contDiff_iff_contDiffAt.2 fun a => ?_, fun R j => ?_⟩, χ.eventuallyEq_one.mono fun a e i => by simp [e]⟩
  · by_cases h : a ∈ O
    exacts [χ.contDiffAt.smul (sm i a (le h)), contDiffAt_const.congr_of_eventuallyEq (off i h)]
  choose C hC using (Unif.const (I := I) χ.contDiff).2 R
  choose D hD using bd
  refine ⟨max 0 (∑ k ∈ .range (j + 1), j.choose k * C k * D (j - k)), fun i a ha => ?_⟩
  by_cases h : a ∈ O
  · have := norm_iteratedFDerivWithin_smul_le (n := j) χ.contDiff.contDiffOn (fun a h => (sm i a (le h)).contDiffWithinAt) o.uniqueDiffOn h (mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ o h] at this
    exact le_max_of_le_right (this.trans (Finset.sum_le_sum fun k _ => mul_le (mul_le le_rfl (hC _ i a ha)) (hD _ i a (le h))))
  · rw [((off i h).iteratedFDeriv ℝ j).eq_of_nhds]; simp

theorem UnifAt.prod [Fintype P] {F : P → I → E → ℂ} {e : P → E} (h : ∀ p, UnifAt (F p) (e p)) :
    UnifAt (fun (i : P → I) a => ∏ p, F p (i p) (a p)) e := by
  choose G hG eq using h
  refine ⟨fun i a => ∏ p, G p (i p) (a p), ?_, (eventually_all.2 fun p => ((continuous_apply p).tendsto e).eventually (eq p)).mono
    fun a h i => by simp only [h]⟩
  induction (Finset.univ : Finset P) using Finset.cons_induction with
  | empty => exact .const (contDiff_const (c := (1 : ℂ)))
  | cons p s _ ih =>
    simp only [Finset.prod_cons]
    exact ((hG p).comp (fun i : P → I => i p) (fun _ => (.proj p : (P → E) →L[ℝ] E)) fun _ => le_rfl).bilin ih (.mul ℝ ℂ)

theorem UnifAt.gd {F : I → E → ℂ} {e} (h : UnifAt F e) (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (J : ℕ) : ∃ C, ∃ δ > (0 : ℝ), ∀ i, ∀ ε ∈ Icc 0 δ,
    ∀ l : List {Y : E // ‖Y‖ ≤ 1}, l.length = J → ‖IteratedDifference₅ (l.map fun p a => a + ε • B p.1 a) (F i) e‖ ≤ C * ε ^ J := by
  obtain ⟨G, h, eq⟩ := h
  have hT (p : {Y : E // ‖Y‖ ≤ 1}) := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B).toContinuousLinearMap.unit_le_opNorm p.1 p.2
  obtain ⟨C, hC⟩ := h.gd _ hT e J
  obtain ⟨δ, p, hδ⟩ := iteratedDifference_congr₂ _ hT eq J
  exact ⟨C, min δ 1, lt_min p one_pos, fun i ε hε l hl => (congrArg _ (hδ ε ⟨hε.1, hε.2.trans inf_le_left⟩ e (by simp [p.le]) l (F i) (G i) hl
    fun a h => h i)).trans_le (hC i ε ⟨hε.1, hε.2.trans inf_le_right⟩ l hl)⟩

end ArtinSoluble.X.Fr.Bd
