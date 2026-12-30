import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Expansion.AffineEquations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
open MvPowerSeries ProP.Family
open ProP.Count (Mat)
open ProP.Comparison (BoundedBy evalAt evalAt_C evalAt_X evalAt_mul evalAt_sum evalAt_smul evalAt_origin)
open ProP.Comparison.Series (isBound_norm isBound_boundedBy)
open ProP.Comparison.Model (hasCoeffsIn_C hasCoeffsIn_X hasCoeffsIn_of_mul)

attribute [local instance] placeAlgebra

variable {ι : ℂ ≃+* ℂ_[2]} {g k : ℕ} {Ω : Mat g ℂ} (M : Model ι Ω) {f : (Fin (g + g) → ℂ) → ℂ}
  {x : Fin (g + g) → ℚ}

theorem norm_eq_one_of_sub_lt {a b : ℂ_[2]} (ha : ‖a‖ = 1) (h : ‖a - b‖ < 1) : ‖b‖ = 1 := by
  rw [← sub_add_cancel b a, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> rw [norm_sub_rev, ha]
  exacts [max_eq_right h.le, h.ne]

theorem norm_eq_one_of_mul {a b : ℂ_[2]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a * b‖ = 1) : ‖b‖ = 1 :=
  hb.antisymm (by simpa only [h, one_mul] using norm_mul_le_of_le ha (le_refl ‖b‖))

variable {M} in
theorem Presentation.boundedBy_sub (E : Presentation M) {y : _ → MvPowerSeries (Fin g) ℂ_[2]} {ρ : ℝ} (hρ : ρ ≤ 1)
    (h0 : ∀ i, constantCoeff (y i) = ι (E.w i 0)) (hb : ∀ i, BoundedBy 1 (y i)) (hX : ∀ j, y (.inl j) = j.elim 1 X)
    (h : ∀ i, BoundedBy ρ ((E.equation i).aeval y)) : ∀ i, BoundedBy ρ (affine M 1 (E.w i) - y i) :=
  boundedBy_sub_of_aeval norm_algebraMap_le (fun _ => constantCoeff_affine ..) h0 hb hρ
    (fun i => Sum.rec (fun j => .inl (by rw [hX, E.w_inl, affine_form])) fun j => .inr (E.jacobian i j))
    E.aeval_affine h

theorem boundedBy_X (a : Fin g) : BoundedBy 1 (X a : MvPowerSeries (Fin g) ℂ_[2]) :=
  hasCoeffsIn_X (R := (NormedField.valuation (K := ℂ_[2])).integer) a

variable {M} in
theorem Presentation.boundedBy (E : Presentation M) (i) : BoundedBy 1 (affine M 1 (E.w i)) := by
  let y : Option (Fin g) ⊕ _ → MvPowerSeries (Fin g) ℂ_[2] := Sum.elim (·.elim 1 X) fun j => C (ι (E.w (.inr j) 0))
  have hb : ∀ i, BoundedBy 1 (y i) := Sum.rec (Option.rec isBound_boundedBy.one boundedBy_X) fun j =>
    hasCoeffsIn_C (R := (NormedField.valuation (K := ℂ_[2])).integer) (E.integral _).origin
  simpa using (E.boundedBy_sub le_rfl (by rintro ((_ | a) | j) <;> simp [y, E.w_inl, form_origin]) hb (fun _ => rfl)
    (fun _ => bound_aeval norm_algebraMap_le isBound_boundedBy hb _) i).add (hb i)

theorem norm_sub_origin_lt (hx : ReducesToZero ι Ω x) {s} (hs : SupLE ι 1 (thetaForm Ω s)) :
    ‖ι (thetaForm Ω s (toComplex x)) - ι (thetaForm Ω s 0) * ι (M.form none (toComplex x))‖ < 1 := by
  simpa [form] using hx (s - thetaForm Ω s 0 • M.r none)
    (by simpa using hs.sub ((M.parameters.integral none).smul hs.origin)) (by simp [M.parameters.value])

variable (H : HasCoordinates ι Ω)
include H

theorem boundedBy_affine (hf : f ∈ ofDegree Ω k) (hb : SupLE ι 1 f) : BoundedBy 1 (affine M k f) := by
  obtain ⟨E⟩ := nonempty_presentation M H
  obtain ⟨n, P, Q, hP, hQ, h1, h⟩ := H.generation _ _ E.generates k f hf hb
  refine hasCoeffsIn_of_mul (R := (NormedField.valuation (K := ℂ_[2])).integer) (q := affine M n (Q.aeval E.w)) ?_ ?_
    (by rw [constantCoeff_affine, h1, map_one])
  · rw [mul_comm, ← affine_mul M (aeval_mem E.mem hQ) hf, h, affine_aeval M E.mem hP]
    exact bound_aeval norm_algebraMap_le isBound_boundedBy E.boundedBy P
  · rw [affine_aeval M E.mem hQ]
    exact bound_aeval norm_algebraMap_le isBound_boundedBy E.boundedBy Q

theorem exists_boundedBy (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (hf : f ∈ ofDegree Ω k) :
    ∃ (n a : ℕ) (t : Fin n → Fin (g + g) → ℤ_[l]), BoundedBy ‖fun i => ι (f (labelPoint a (t i)))‖ (affine M k f) := by
  obtain ⟨n, a, t, e, he, h⟩ := H.interpolation k l hl
  refine ⟨n, a, t, ?_⟩
  rw [← congrArg (affine M k) (h f hf), affine_sum M fun i => (he i).1]
  exact isBound_boundedBy.sum (norm_nonneg _) fun i _ => isBound_boundedBy.mono
    (isBound_boundedBy.smul _ (boundedBy_affine M H (he i).1 (he i).2))
    ((mul_one _).trans_le (norm_le_pi_norm (fun i => ι (f (labelPoint a (t i)))) i))

theorem isSmall_affine {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (hf : f ∈ ofDegree Ω k)
    (h : ∀ a (t : Fin (g + g) → ℤ_[l]), ‖ι (f (labelPoint a t))‖ < 1) : IsSmall (affine M k f) :=
  let ⟨_, a, t, b⟩ := exists_boundedBy M H l hl hf
  ⟨_, (pi_norm_lt_iff one_pos).2 fun i => h a (t i), b⟩

section values
variable (hx : ReducesToZero ι Ω x)
include hx

theorem norm_form_eq_one : ‖ι (M.form none (toComplex x))‖ = 1 :=
  let ⟨_, hs, h1⟩ := H.unit x
  norm_eq_one_of_mul hs.origin (M.parameters.integral _ _)
    (norm_eq_one_of_sub_lt (by simp [h1]) (norm_sub_origin_lt M hx hs))

theorem form_ne_zero : ι (M.form none (toComplex x)) ≠ 0 := fun h => by simpa [h] using norm_form_eq_one M H hx

theorem norm_point_lt : ‖M.point x‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by
  rw [point, map_div₀, norm_div, norm_form_eq_one M H hx, div_one]
  exact hx _ (M.parameters.integral _) (M.parameters.value _)

theorem norm_evalAt_sub_lt {h : MvPowerSeries (Fin g) ℂ_[2]} (hb : BoundedBy 1 h) :
    ‖evalAt (M.point x) h - constantCoeff h‖ < 1 :=
  lt_of_le_of_lt (by simpa [evalAt_origin] using hb.norm_evalAt_sub_le (b := 0) (norm_point_lt M H hx) (by simp))
    (norm_point_lt M H hx)

theorem evalAt_coordinate (E : Presentation M) : (fun i => evalAt (M.point x) (affine M 1 (E.w i))) =
    fun i => ι (E.w i (toComplex x)) * (ι (M.form none (toComplex x)))⁻¹ := by
  have ne := form_ne_zero M H hx
  refine eq_of_aeval_eq norm_algebraMap_le (P := E.equation) (fun i => (E.integral i).origin)
    (fun i => constantCoeff_affine M 1 (E.w i) ▸ norm_evalAt_sub_lt M H hx (E.boundedBy i)) (fun i => ?_)
    (fun i => Sum.forall.2 ⟨fun j => .inl ?_, fun j => .inr (E.jacobian i j)⟩) fun i => ?_
  · obtain ⟨s, hs⟩ := E.isForm i
    rw [← div_eq_mul_inv, div_sub' ne, norm_div, norm_form_eq_one M H hx, div_one, mul_comm, hs]
    exact norm_sub_origin_lt M hx (hs ▸ E.integral i)
  · rw [E.w_inl, affine_form]
    cases j
    · simpa [mul_inv_cancel₀ ne] using evalAt_C (a := M.point x) (1 : ℂ_[2])
    · simp [evalAt_X, point, div_eq_mul_inv]
  · rw [← evalAt_aeval norm_algebraMap_le E.boundedBy (norm_point_lt M H hx), E.aeval_affine,
      aeval_mul_of_isHomogeneous (E.homogeneous i), aeval_value, E.aeval_eq]
    simp [evalAt]

theorem evalAt_affine (hf : f ∈ ofDegree Ω k) (hb : SupLE ι 1 f) :
    evalAt (M.point x) (affine M k f) = ι (f (toComplex x)) * (ι (M.form none (toComplex x)))⁻¹ ^ k := by
  obtain ⟨E⟩ := nonempty_presentation M H
  have forms {n} {P : MvPolynomial _ (Charts.integers ι)} (hP : P.IsHomogeneous n) :
      evalAt (M.point x) (affine M n (P.aeval E.w)) =
        ι (P.aeval E.w (toComplex x)) * (ι (M.form none (toComplex x)))⁻¹ ^ n := by
    rw [affine_aeval M E.mem hP, evalAt_aeval norm_algebraMap_le E.boundedBy (norm_point_lt M H hx),
      evalAt_coordinate M H hx, aeval_mul_of_isHomogeneous hP, aeval_value]
  obtain ⟨n, P, Q, hP, hQ, h1, h⟩ := H.generation _ _ E.generates k f hf hb
  have bound := boundedBy_affine M H (aeval_mem E.mem hQ) (supLE_aeval E.integral Q)
  refine mul_left_cancel₀ (a := evalAt (M.point x) (affine M n (Q.aeval E.w))) (fun h0 => ?_) ?_
  · simpa [h0, constantCoeff_affine, h1] using norm_evalAt_sub_lt M H hx bound
  rw [← evalAt_mul bound.isConvergent (boundedBy_affine M H hf hb).isConvergent (norm_point_lt M H hx),
    ← affine_mul M (aeval_mem E.mem hQ) hf, h, forms hP, forms hQ, ← h, Pi.mul_apply, map_mul]
  ring

end values

theorem hasSeries : HasSeries M where
  boundedBy k C f hf hb := by
    obtain ⟨n, a, t, h⟩ := exists_boundedBy M H 3 (by decide) hf
    rw [quotient_pow]
    exact isBound_boundedBy.mono h ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hb.origin)).2 fun _ => hb _)
  norm _ hx := ⟨norm_point_lt M H hx, norm_form_eq_one M H hx⟩
  evalAt_eq x hx k f hf := by
    obtain ⟨n, a, t, e, he, h⟩ := H.interpolation k 3 (by decide)
    rw [quotient_pow, ← h f hf, affine_sum M fun i => (he i).1,
      evalAt_sum _ (fun i => (boundedBy_affine M H (he i).1 (he i).2).isConvergent.smul _) (norm_point_lt M H hx)]
    simp [evalAt_smul, evalAt_affine M H hx (he _).1 (he _).2, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Expansion
