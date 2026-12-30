import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.DyadicMeans
import Gln.GaussianModel.Foundations.Motives.FlagCodes.Speeds
noncomputable section
namespace GaussianCohomology.Spin.Cocycle
open Set Function Filter Topology MeasureTheory Matrix Submodule
open scoped RealInnerProductSpace
variable {ι τ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {κ b : ℝ} {e : ℕ → ι} {w : ι → H}

def Spans (w : ℕ → H) : Prop := ∀ x y, (∀ᶠ j in atTop, ⟪w j, x⟫ = ⟪w j, y⟫) → x = y

section
variable (tight : ∀ p q, HasMean (fun j => ⟪w (e j), w p⟫ * ⟪w (e j), w q⟫) (κ * ⟪w p, w q⟫)) (trace : HasMean (fun j => ⟪w (e j), w (e j)⟫) (κ * b))
include tight

theorem spans_of_tight (p : 0 < κ) (s : span ℝ (range w) = ⊤) : Spans fun j => w (e j) := by
  have k q (x : H) : HasMean (fun j => ⟪w (e j), x⟫ * ⟪w (e j), w q⟫) (κ * ⟪x, w q⟫) := by
    induction s.ge (mem_top (x := x)) using span_induction with
    | mem _ m => obtain ⟨p, rfl⟩ := m; exact tight p q
    | zero => simpa using .const 0
    | add _ _ _ _ h k => simpa [inner_add_left, inner_add_right, mul_add, add_mul] using h.add k
    | smul c _ _ h => simpa [inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm κ] using h.mul c
  refine fun x y h => innerSL_inj (𝕜 := ℝ) |>.1 (ContinuousLinearMap.coe_injective (LinearMap.ext_on_range s fun q => ?_))
  simpa [p.ne', sub_eq_zero] using ((k q x).sub (k q y)).eq (y := 0) (h.mono (by simp +contextual))

include trace

theorem mean_minor [Fintype τ] [DecidableEq τ] {t : τ → ι} (i : LinearIndependent ℝ (w ∘ t)) :
    HasMean (fun j => (gram ℝ (w ∘ Sum.elim t fun _ : Unit => e j)).det) ((gram ℝ (w ∘ t)).det * (κ * (b - Fintype.card τ))) := by
  set P := gram ℝ (w ∘ t)
  have : Invertible P := (posDef_gram_of_linearIndependent i).isUnit.invertible
  convert (trace.sub (.sum .univ fun r => .sum .univ fun s => (tight (t r) (t s)).mul (⅟P s r))).mul P.det using 2 with j
  · rw [show gram ℝ (w ∘ Sum.elim t fun _ : Unit => e j) =
      fromBlocks P (.of fun r _ => ⟪w (e j), w (t r)⟫) (.of fun _ r => ⟪w (e j), w (t r)⟫) (.of fun _ _ => ⟪w (e j), w (e j)⟫) by
        ext (_ | _) (_ | _) <;> simp [P, real_inner_comm], det_fromBlocks₁₁, det_unique (n := Unit)]
    simp only [Matrix.sub_apply, Matrix.mul_apply, of_apply, Finset.sum_mul]; congr! 4; ring
  · rw [mul_sub, ← Matrix.trace_one (n := τ) (R := ℝ), ← mul_invOf_self P]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]; congr! 3 with r _ s
    rw [show P r s = ⟪w (t r), w (t s)⟫ from rfl]; ring

theorem finrank_span (p : 0 < κ) : FiniteDimensional ℝ (span ℝ (range w)) ∧ b = Module.finrank ℝ (span ℝ (range w)) := by
  classical
  obtain ⟨τ, t, -, s, i⟩ := exists_linearIndependent' ℝ w
  have : Fintype τ := fintypeOfFinsetCardLe ⌊b⌋₊ fun S => Nat.le_floor <| by
    have i : LinearIndependent ℝ (w ∘ fun r : S => t r) := i.comp _ Subtype.val_injective
    have := (mean_minor tight trace i).nonneg fun _ => (posSemidef_gram ..).det_nonneg
    simpa [p, (posDef_gram_of_linearIndependent i).det_pos] using this
  have f : FiniteDimensional ℝ (span ℝ (range w)) := s ▸ .span_of_finite _ (finite_range _)
  have r : Module.finrank ℝ (span ℝ (range w)) = Fintype.card τ := s ▸ finrank_span_eq_card i
  have := (mean_minor tight trace i).eq (y := 0) <| .of_forall fun j => by_contra fun n => by
    have := (finrank_span_eq_card (linearIndependent_of_det_gram_ne_zero n)).ge.trans (finrank_mono (span_mono (range_comp_subset_range _ w)))
    simp [r] at this
  exact ⟨f, by simpa [r, p.ne', (posDef_gram_of_linearIndependent i).det_pos.ne', sub_eq_zero] using this⟩

end

theorem IsArray.ae_vectors [Countable ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → ι → Ω → ℝ}
    (h : IsArray μ X κ b) (pos : 0 < κ) (inj : Injective e) : ∀ᵐ ω ∂μ, ∃ n : ℕ, b = n ∧ ∃ w : ι → EuclideanSpace ℝ (Fin n),
      (∀ p q, p ≠ q → ⟪w p, w q⟫ = X p q ω) ∧ (∀ p, ‖w p‖ ≤ √κ⁻¹) ∧ Spans fun j => w (e j) := by
  have ev p : ∀ᶠ j in atTop, e j ≠ p := Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually (eventually_cofinite_ne p)
  filter_upwards [h.ae_kernel inj] with ω ⟨K, k, tr⟩
  obtain ⟨H, _, _, _, w, i⟩ := GaussianFoundations.Motives.Arms.exists_hilbert (K := fun p q => κ⁻¹ * K p q)
    (fun p q => by rw [sub_eq_zero.1 (((k p q).1.sub (k q p).1).eq (by simp [mul_comm]))]) fun s c => by
      refine (HasMean.sum s fun p => .sum s fun q => ((k p q).1.mul κ⁻¹).mul (c p * c q)).nonneg fun j => ?_
      refine le_of_le_of_eq (b := κ⁻¹ * (∑ p ∈ s, c p * X p (e j) ω) ^ 2) (by positivity) ?_
      simp only [sq, Finset.sum_mul, Finset.mul_sum]; congr! 2; ring
  have off p q (n : p ≠ q) : ⟪w p, w q⟫ = X p q ω := by simp [i, (k p q).2.2 n, pos.ne']
  have tight p q : HasMean (fun j => ⟪w (e j), w p⟫ * ⟪w (e j), w q⟫) (κ * ⟪w p, w q⟫) := by
    rw [i, mul_inv_cancel_left₀ pos.ne']
    exact (k p q).1.congr (((ev p).and (ev q)).mono fun j n => by simp [off _ _ n.1, off _ _ n.2, h.symm (e j)])
  obtain ⟨_, r⟩ := finrank_span (b := b) tight (by simp only [i]; convert tr.mul κ⁻¹ using 1; field_simp) pos
  let f := (stdOrthonormalBasis ℝ (span ℝ (range w))).repr
  refine ⟨_, r, f ∘ fun p => ⟨w p, subset_span ⟨p, rfl⟩⟩, by simpa using off, fun p => Real.le_sqrt_of_sq_le ?_, spans_of_tight (by simpa using tight) pos ?_⟩
  · grw [Function.comp_apply, f.norm_map, ← real_inner_self_eq_norm_sq, Submodule.coe_inner, i, le_abs_self (K p p), (k p p).2.1, mul_one]
  · rw [range_comp]
    exact (span_image f.toLinearEquiv.toLinearMap).trans (by rw [(span_range_subtype_eq_top_iff _ _).2 rfl]; simp)

end GaussianCohomology.Spin.Cocycle
