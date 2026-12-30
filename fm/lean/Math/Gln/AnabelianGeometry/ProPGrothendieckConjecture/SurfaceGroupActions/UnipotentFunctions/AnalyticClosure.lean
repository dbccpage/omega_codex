import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorProperties
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (iteratedDifference_concat iteratedDifference_mul_left iteratedDifference_mul_right₂ iteratedDifference_comp_mulEquiv)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem hasAugmentationDecay_mul_left {M δ : ℝ} {f : X.F} (h : HasAugmentationDecay M δ f) (x : X.Q) : HasAugmentationDecay M δ fun y => f (x * y) :=
  ⟨h.1.comp (continuous_const_mul x), fun l y => by rw [iteratedDifference_mul_left]; exact (h.2 (l.map fun z => x * z * x⁻¹) (x * y)).trans_eq (by simp)⟩

theorem hasAugmentationDecay_mul_right {M δ : ℝ} {f : X.F} (h : HasAugmentationDecay M δ f) (x : X.Q) : HasAugmentationDecay M δ fun y => f (y * x) :=
  ⟨h.1.comp (continuous_mul_const x), fun l y => by rw [iteratedDifference_mul_right₂]; exact h.2 l (y * x)⟩

theorem k0_cont (e : X.E) : Continuous fun q => X.κ e q :=
  X.con.2.2.comp (continuous_const.prodMk continuous_id)

theorem hasAugmentationDecay_comp_action {M δ : ℝ} {f : X.F} (h : HasAugmentationDecay M δ f) (e : X.E) : HasAugmentationDecay M δ (f ∘ X.κ e) :=
  ⟨h.1.comp (k0_cont e), fun l y => by
    rw [show f ∘ X.κ e = fun y => f (X.κ e y) from rfl, iteratedDifference_comp_mulEquiv]; exact (h.2 (l.map (X.κ e)) (X.κ e y)).trans_eq (by simp)⟩

theorem hasAugmentationDecay_translate_sub {M δ : ℝ} {f : X.F} (h : HasAugmentationDecay M δ f) (x : X.Q) : HasAugmentationDecay (M * δ) δ fun y => f (x * y) - f y :=
  ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l y => by
    have := h.2 (l ++ [x]) y
    rw [iteratedDifference_concat, List.length_append, List.length_singleton, pow_succ] at this
    exact this.trans_eq (by ring)⟩

theorem norm_iteratedDifference_mul_le₂ {δ : ℝ} : ∀ n (l : List X.Q), l.length = n → ∀ (M M' : ℝ) (f h : X.F), HasAugmentationDecay M δ f → HasAugmentationDecay M' δ h →
    ∀ y, ‖IteratedDifference₂ l (f * h) y‖ ≤ M * M' * δ ^ n := by
  intro n
  induction n with
  | zero =>
    intro l hl M M' f h a b y
    obtain rfl := List.length_eq_zero_iff.1 hl
    simp only [IteratedDifference₂, Pi.mul_apply, norm_mul, pow_zero, mul_one]
    exact mul_le_mul (by simpa [IteratedDifference₂] using a.2 [] y) (by simpa [IteratedDifference₂] using b.2 [] y) (norm_nonneg _) (ev_nn a)
  | succ n i =>
    intro l hl M M' f h a b y
    have ne : l ≠ [] := by rintro rfl; simp at hl
    rw [← List.dropLast_append_getLast ne, iteratedDifference_concat]
    have hl' : l.dropLast.length = n := by simp [hl]
    have e : (fun y => (f * h) (l.getLast ne * y) - (f * h) y) = (fun y => f (l.getLast ne * y) - f y) * (fun y => h (l.getLast ne * y)) +
        f * fun y => h (l.getLast ne * y) - h y := by
      funext y; simp only [Pi.mul_apply, Pi.add_apply]; ring
    rw [e, show IteratedDifference₂ l.dropLast (_ + _) = IteratedDifference₂ l.dropLast _ + IteratedDifference₂ l.dropLast _ from (iteratedDifferenceLinearMap l.dropLast).map_add _ _, Pi.add_apply]
    have u := i _ hl' _ _ _ _ (hasAugmentationDecay_translate_sub a (l.getLast ne)) (hasAugmentationDecay_mul_left b (l.getLast ne)) y
    have w := i _ hl' _ _ _ _ a (hasAugmentationDecay_translate_sub b (l.getLast ne)) y
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u.trans_eq (by ring)) (w.trans_eq (by ring)))

theorem hasAugmentationDecay_mul {M M' δ : ℝ} {f h : X.F} (a : HasAugmentationDecay M δ f) (b : HasAugmentationDecay M' δ h) : HasAugmentationDecay (M * M') δ (f * h) :=
  ⟨a.1.mul b.1, fun l y => norm_iteratedDifference_mul_le₂ _ l rfl M M' f h a b y⟩

theorem k0_ac_iff {f : X.F} : HasGeometricDecay f ↔ f ∈ evS X := Iff.rfl

theorem k0_ac_mul {f h : X.F} (a : HasGeometricDecay f) (b : HasGeometricDecay h) : HasGeometricDecay (f * h) := by
  obtain ⟨M, δ, d, a⟩ := a
  obtain ⟨M', ε, e, b⟩ := b
  exact ⟨M * M', max 0 (max δ ε), by simp [d, e], hasAugmentationDecay_mul (ev_mono a le_rfl (by simp) (by simp)) (ev_mono b le_rfl (by simp) (by simp))⟩

theorem k0_ac (f h : X.F) (c : ℂ_[p]) (a : HasGeometricDecay f) (b : HasGeometricDecay h) : HasGeometricDecay (f + h) ∧ HasGeometricDecay (c • f) ∧ HasGeometricDecay (f * h) ∧ (∀ e, HasGeometricDecay (f ∘ X.κ e)) ∧
    ∀ x y : X.Q, HasGeometricDecay fun q : X.Q => f (x * q * y) :=
  ⟨(evS X).add_mem a b, (evS X).smul_mem c a, k0_ac_mul a b, fun e => let ⟨M, δ, d, a⟩ := a; ⟨M, δ, d, hasAugmentationDecay_comp_action a e⟩,
    fun x y => let ⟨M, δ, d, a⟩ := a; ⟨M, δ, d, hasAugmentationDecay_mul_left (hasAugmentationDecay_mul_right a y) x⟩⟩

end ProPGrothendieck.SurfaceGroupOuterActions.K
