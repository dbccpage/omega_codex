import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem iteratedDifference_concat {Q A : Type} [Mul Q] [Sub A] (l : List Q) (x : Q) (f : Q → A) :
    IteratedDifference₂ (l ++ [x]) f = IteratedDifference₂ l (fun y => f (x * y) - f y) := by
  induction l with
  | nil => rfl
  | cons a l i => funext y; simp only [List.cons_append, IteratedDifference₂, i]

theorem iteratedDifference_mul_left {Q A : Type} [Group Q] [Sub A] (l : List Q) (x : Q) (f : Q → A) :
    IteratedDifference₂ l (fun y => f (x * y)) = fun y => IteratedDifference₂ (l.map fun z => x * z * x⁻¹) f (x * y) := by
  induction l with
  | nil => rfl
  | cons a l i =>
    funext y; simp only [List.map_cons, IteratedDifference₂, i]
    rw [show x * a * x⁻¹ * (x * y) = x * (a * y) by group]

theorem iteratedDifference_mul_right₂ {Q A : Type} [Group Q] [Sub A] (l : List Q) (x : Q) (f : Q → A) :
    IteratedDifference₂ l (fun y => f (y * x)) = fun y => IteratedDifference₂ l f (y * x) := by
  induction l with
  | nil => rfl
  | cons a l i => funext y; simp only [IteratedDifference₂, i, mul_assoc]

theorem iteratedDifference_comp_mulEquiv {Q A : Type} [Group Q] [Sub A] (l : List Q) (φ : Q ≃* Q) (f : Q → A) :
    IteratedDifference₂ l (fun y => f (φ y)) = fun y => IteratedDifference₂ (l.map φ) f (φ y) := by
  induction l with
  | nil => rfl
  | cons a l i => funext y; simp only [List.map_cons, IteratedDifference₂, i, map_mul]

theorem hasGeometricDifferenceBound_mul_left {M δ : ℝ} {f : X.F} (h : HasGeometricDifferenceBound M δ f) (x : X.Q) : HasGeometricDifferenceBound M δ fun y => f (x * y) :=
  ⟨h.1.comp (continuous_const_mul x), fun l y => by rw [iteratedDifference_mul_left]; exact (h.2 (l.map fun z => x * z * x⁻¹) (x * y)).trans_eq (by simp)⟩

theorem hasGeometricDifferenceBound_mul_right {M δ : ℝ} {f : X.F} (h : HasGeometricDifferenceBound M δ f) (x : X.Q) : HasGeometricDifferenceBound M δ fun y => f (y * x) :=
  ⟨h.1.comp (continuous_mul_const x), fun l y => by rw [iteratedDifference_mul_right₂]; exact h.2 l (y * x)⟩

theorem k0_cont (e : X.E) : Continuous fun q => X.κ e q :=
  X.con.2.2.comp (continuous_const.prodMk continuous_id)

theorem hasGeometricDifferenceBound_comp_action {M δ : ℝ} {f : X.F} (h : HasGeometricDifferenceBound M δ f) (e : X.E) : HasGeometricDifferenceBound M δ (f ∘ X.κ e) :=
  ⟨h.1.comp (k0_cont e), fun l y => by
    rw [show f ∘ X.κ e = fun y => f (X.κ e y) from rfl, iteratedDifference_comp_mulEquiv]; exact (h.2 (l.map (X.κ e)) (X.κ e y)).trans_eq (by simp)⟩

theorem hasGeometricDifferenceBound_difference {M δ : ℝ} {f : X.F} (h : HasGeometricDifferenceBound M δ f) (x : X.Q) : HasGeometricDifferenceBound (M * δ) δ fun y => f (x * y) - f y :=
  ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l y => by
    have := h.2 (l ++ [x]) y
    rw [iteratedDifference_concat, List.length_append, List.length_singleton, pow_succ] at this
    exact this.trans_eq (by ring)⟩

theorem norm_iteratedDifference_mul_le {δ : ℝ} : ∀ n (l : List X.Q), l.length = n → ∀ (M M' : ℝ) (f h : X.F), HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound M' δ h →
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
    have u := i _ hl' _ _ _ _ (hasGeometricDifferenceBound_difference a (l.getLast ne)) (hasGeometricDifferenceBound_mul_left b (l.getLast ne)) y
    have w := i _ hl' _ _ _ _ a (hasGeometricDifferenceBound_difference b (l.getLast ne)) y
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u.trans_eq (by ring)) (w.trans_eq (by ring)))

theorem hasGeometricDifferenceBound_mul {M M' δ : ℝ} {f h : X.F} (a : HasGeometricDifferenceBound M δ f) (b : HasGeometricDifferenceBound M' δ h) : HasGeometricDifferenceBound (M * M') δ (f * h) :=
  ⟨a.1.mul b.1, fun l y => norm_iteratedDifference_mul_le _ l rfl M M' f h a b y⟩

theorem k0_ac_iff {f : X.F} : IsAnalyticFunction₂ f ↔ f ∈ evS X := Iff.rfl

theorem k0_ac_mul {f h : X.F} (a : IsAnalyticFunction₂ f) (b : IsAnalyticFunction₂ h) : IsAnalyticFunction₂ (f * h) := by
  obtain ⟨M, δ, d, a⟩ := a
  obtain ⟨M', ε, e, b⟩ := b
  exact ⟨M * M', max 0 (max δ ε), by simp [d, e], hasGeometricDifferenceBound_mul (ev_mono a le_rfl (by simp) (by simp)) (ev_mono b le_rfl (by simp) (by simp))⟩

theorem k0_ac (f h : X.F) (c : ℂ_[p]) (a : IsAnalyticFunction₂ f) (b : IsAnalyticFunction₂ h) : IsAnalyticFunction₂ (f + h) ∧ IsAnalyticFunction₂ (c • f) ∧ IsAnalyticFunction₂ (f * h) ∧ (∀ e, IsAnalyticFunction₂ (f ∘ X.κ e)) ∧
    ∀ x y : X.Q, IsAnalyticFunction₂ fun q : X.Q => f (x * q * y) :=
  ⟨(evS X).add_mem a b, (evS X).smul_mem c a, k0_ac_mul a b, fun e => let ⟨M, δ, d, a⟩ := a; ⟨M, δ, d, hasGeometricDifferenceBound_comp_action a e⟩,
    fun x y => let ⟨M, δ, d, a⟩ := a; ⟨M, δ, d, hasGeometricDifferenceBound_mul_left (hasGeometricDifferenceBound_mul_right a y) x⟩⟩

end ProPGrothendieck.SurfaceGroupOuterActions.A
