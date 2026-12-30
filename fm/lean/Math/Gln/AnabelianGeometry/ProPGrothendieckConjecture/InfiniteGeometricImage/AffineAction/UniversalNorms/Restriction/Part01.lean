import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (lm lg_indicator₂ log_form_isForm lg_add_smul_of_form log_zero_form mu_log_left_eq_mu_smul_sub_log_right form_apply_one_eq_zero form_apply_inv formSubmodule)
open ProPGrothendieck.SO.C (Ho_indicator_and_eq_zero_of_restrict isForm_padicComplex_comp exists_monoidHom_eq_form intersection_numbers_exist)
open ProPGrothendieck.SO.U (exists_isIntersectionPairingFamily u_ho isPairingDual_iff IsPairingDual)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {U O : Subgroup Y.Q} {k : ℕ}

theorem word_lg_zero (w : List D) : w.foldr (lg ·.1) (0 : Y.Q → ℂ_[p]) = 0 := by
  induction w with
  | nil => rfl
  | cons t w ih => exact (congrArg (lg t.1) ih).trans log_zero_form

theorem lm_one₂ : lm p (zC p ((1 : ℤ_[p]ˣ) : ℤ_[p])) = 0 := Tendsto.limUnder_eq (by simp)

variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1)
include hD

theorem Ho_word_lg (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) (w : List D) : IsZeroExtendedHom U (w.foldr (lg ·.1) l) := by
  induction w with
  | nil => exact a
  | cons t w ih => exact log_form_isForm (hD t.1 t.2).1 o ih

theorem indicator_word_lg (o : IsOpen (O : Set Y.Q)) (l : Y.Q → ℂ_[p]) (w : List D) : Set.indicator O (w.foldr (lg ·.1) l) = w.foldr (lg ·.1) (Set.indicator O l) := by
  induction w with
  | nil => rfl
  | cons t w ih => exact (lg_indicator₂ (hD t.1 t.2).1 o _).symm.trans (congrArg (lg t.1) ih)

theorem word_lg_add_smul (o : IsOpen (U : Set Y.Q)) {l m : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) (b : IsZeroExtendedHom U m) (c : ℂ_[p]) (w : List D) :
    w.foldr (lg ·.1) (l + c • m) = w.foldr (lg ·.1) l + c • w.foldr (lg ·.1) m := by
  induction w with
  | nil => rfl
  | cons t w ih => exact (congrArg (lg t.1) ih).trans (lg_add_smul_of_form (hD t.1 t.2).1 o (Ho_word_lg hD o a w) (Ho_word_lg hD o b w) c)

theorem word_lg_smul (o : IsOpen (U : Set Y.Q)) {m : Y.Q → ℂ_[p]} (b : IsZeroExtendedHom U m) (c : ℂ_[p]) (w : List D) : w.foldr (lg ·.1) (c • m) = c • w.foldr (lg ·.1) m := by
  have := word_lg_add_smul hD o (formSubmodule U).zero_mem b c w
  rwa [zero_add, word_lg_zero, zero_add] at this

theorem word_lg_skew_pairing (o : IsOpen (U : Set Y.Q)) {g} {x : Fin g ⊕ Fin g → U} (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {b : Y.Q → ℂ_[p]} (hb : IsZeroExtendedHom U b) (w : List D) : ∀ {a : Y.Q → ℂ_[p]}, IsZeroExtendedHom U a →
    ∃ ε : ℂ_[p], mu (fun i => a (x i)) (fun i => w.foldr (lg ·.1) b (x i)) = ε * mu (fun i => w.reverse.foldr (lg ·.1) a (x i)) fun i => b (x i) := by
  induction w with
  | nil => exact fun _ => ⟨1, (one_mul _).symm⟩
  | cons t w ih =>
    intro a ha
    obtain ⟨ε, e⟩ := ih (log_form_isForm (hD t.1 t.2).1 o ha)
    have s := mu_log_left_eq_mu_smul_sub_log_right (hD t.1 t.2).1 (hD t.1 t.2).2 o sf ha (Ho_word_lg hD o hb w)
    rw [lm_one₂] at s
    refine ⟨-ε, ?_⟩
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [neg_mul, ← e, s]
    simp only [mu, Pi.sub_apply, zero_smul, Pi.zero_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem longest_word_eq_zero_on_roots (o : IsOpen (U : Set Y.Q)) (hb : RootDualWordSpan D k U = ⊥) {z} (r : IsRootDifference D U z) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) (w : List D) (e : w.length = k) : w.foldr (lg ·.1) l z = 0 := by
  have mz : z ∈ U := by
    obtain ⟨_, _, _, c, i, j, _, _, _, rfl⟩ := r
    exact mul_mem (c i).2 (inv_mem (c j).2)
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨f, hf⟩ := exists_monoidHom_eq_form (u_ho h o mz)
  have hz : IsZeroExtendedHom U (zC p ∘ I U z) := isForm_padicComplex_comp (u_ho h o mz)
  have dz : IsPairingDual U z f := (isPairingDual_iff h o mz f).2 ⟨1, fun y => by simp [← hf]⟩
  have dy : IsPairingWith U z (zC p ∘ I U z) := ⟨hz, f, dz, fun y => by simp [hf]⟩
  obtain ⟨g, x, χ, l', c, uv, du, e'⟩ := dz
  have el : l' = zC p c • (zC p ∘ I U z) := funext fun q => by
    by_cases m : q ∈ U
    · have := e' ⟨q, m⟩
      rw [← hf ⟨q, m⟩] at this
      simpa using this
    · simp [du.1.2.1 q m, (u_ho h o mz).2.1 q m]
  obtain ⟨ε, s⟩ := word_lg_skew_pairing hD o uv.2.1 a w du.1
  have v : w.reverse.foldr (lg ·.1) (zC p ∘ I U z) = 0 := (Submodule.mem_bot ℂ_[p]).1 (hb ▸ Submodule.subset_span ⟨w.reverse, _, z, by simpa using e, r, dy, rfl⟩)
  rw [← du.2 _ (Ho_word_lg hD o a w), s, el, word_lg_smul hD o hz, v]
  simp [mu]

theorem Ho_and_eq_zero_on_roots_of_mem_Fa (o : IsOpen (U : Set Y.Q)) {f} (hf : f ∈ LongestWordImages D k U) : IsZeroExtendedHom U f ∧ (RootDualWordSpan D k U = ⊥ → ∀ z, IsRootDifference D U z → f z = 0) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨w, l, e, a, rfl⟩ := h
    exact ⟨Ho_word_lg hD o a w, fun hb z r => longest_word_eq_zero_on_roots hD o hb r a w e⟩
  | zero => exact ⟨(formSubmodule U).zero_mem, fun _ _ _ => rfl⟩
  | add f g _ _ a b => exact ⟨(formSubmodule U).add_mem a.1 b.1, fun hb z r => by simp [a.2 hb z r, b.2 hb z r]⟩
  | smul c f _ a => exact ⟨(formSubmodule U).smul_mem c a.1, fun hb z r => by simp [a.2 hb z r]⟩

theorem eq_zero_on_Xb_of_mem_Fa (o : IsOpen (U : Set Y.Q)) {f} (hf : f ∈ LongestWordImages D k U) (hb : RootDualWordSpan D k U = ⊥) {y} (hy : y ∈ SaturatedRootWordKernelSum D k U) : f y = 0 := by
  obtain ⟨H, R⟩ := Ho_and_eq_zero_on_roots_of_mem_Fa hD o hf
  have : y ∈ U ∧ f y = 0 := by
    induction hy using Subgroup.closure_induction with
    | mem y h => exact ⟨h.1, h.2 f hf (R hb)⟩
    | one => exact ⟨U.one_mem, form_apply_one_eq_zero H⟩
    | mul y z _ _ a b => exact ⟨mul_mem a.1 b.1, by rw [H.2.2 _ a.1 _ b.1, a.2, b.2, add_zero]⟩
    | inv y _ a => exact ⟨inv_mem a.1, by rw [form_apply_inv H a.1, a.2, neg_zero]⟩
  exact this.2

omit hD in
theorem indicator_add_smul (f g : Y.Q → ℂ_[p]) (c : ℂ_[p]) : Set.indicator (O : Set Y.Q) (f + c • g) = Set.indicator O f + c • Set.indicator O g := funext fun q => by
  by_cases m : q ∈ (O : Set Y.Q) <;> simp [m]

theorem indicator_mem_Fa (o : IsOpen (O : Set Y.Q)) (le : O ≤ U) {f} (hf : f ∈ LongestWordImages D k U) : Set.indicator O f ∈ LongestWordImages D k O := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨w, l, e, a, rfl⟩ := h
    exact Submodule.subset_span ⟨w, _, e, (Ho_indicator_and_eq_zero_of_restrict a o le).1, indicator_word_lg hD o l w⟩
  | zero => simp
  | add f g _ _ a b => rw [← one_smul ℂ_[p] g, indicator_add_smul, one_smul]; exact add_mem a b
  | smul c f _ a => rw [← zero_add (c • f), indicator_add_smul]; simpa using Submodule.smul_mem _ c a

end ProPGrothendieck.SO.A
