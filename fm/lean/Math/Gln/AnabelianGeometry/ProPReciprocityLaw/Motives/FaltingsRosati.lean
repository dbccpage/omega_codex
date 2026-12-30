import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesComplexStructure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Semisimple
open Matrix Family Subvarieties

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n]

open MatrixOrder in
theorem eq_zero_of_trace_adjoint_mul {S x y : Matrix n n ℝ} (hS : S.PosDef) (h : S * y = xᴴ * S)
    (h0 : (y * x).trace = 0) : x = 0 := by
  obtain ⟨C, hC, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hS.isStrictlyPositive
  let _ := hC.invertible
  have : (C * x * C⁻¹)ᴴ = C * y * C⁻¹ := by
    refine hC.star.mul_left_cancel ?_
    rw [← mul_assoc, ← mul_assoc, h, star_eq_conjTranspose, ← conjTranspose_mul]
    simp [mul_assoc]
  have : C * x * C⁻¹ = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, this, ← mul_assoc, trace_mul_comm]
    simpa [mul_assoc] using h0
  simpa [mul_assoc] using congr(C⁻¹ * $this * C)

theorem eq_zero_of_trace_mul [CharZero F] {E : Set (Matrix n n ℤ)} {S : Matrix n n ℝ} (hS : S.PosDef)
    (adjoint : ∀ φ ∈ E, ∃ ψ ∈ E, S * ψ.map Int.cast = (φ.map Int.cast)ᵀ * S) {x : Matrix n n F}
    (hx : x ∈ Submodule.span F ((Matrix.map · (Int.cast : ℤ → F)) '' E))
    (h : ∀ ψ ∈ E, (ψ.map Int.cast * x).trace = 0) : x = 0 := by
  choose! ψ hψ adjoint using adjoint
  obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun F).1 hx
  suffices ∀ l : F →+ ℝ, x.map l = 0 from Matrix.ext fun i j =>
    (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by
      simpa using congr($(this ((Rat.castHom ℝ).toAddMonoidHom.comp l.toAddMonoidHom)) i j)
  intro l
  have linear (k : ℤ) (a : F) : l (k * a) = k * l a := by simpa using map_zsmul l k a
  refine eq_zero_of_trace_adjoint_mul hS (y := ∑ φ, l (c φ) • (ψ φ).map Int.cast) ?_ ?_
  · have : x.map l = ∑ φ, l (c φ) • φ.1.map Int.cast := by
      ext
      simp [← hc, Matrix.sum_apply, ← Int.cast_comm, linear]
    simp [this, Finset.mul_sum, Finset.sum_mul, transpose_sum, fun φ : s => adjoint φ (hs φ.2)]
  · have zero (φ : s) : ((ψ φ).map Int.cast * x.map l).trace = 0 := by
      simpa [trace, mul_apply, linear] using congrArg l (h _ (hψ φ (hs φ.2)))
    simp [Finset.sum_mul, zero]

theorem isSemisimpleRing_of_trace {D : Subalgebra F (Matrix n n F)}
    (h : ∀ x ∈ D, (∀ y ∈ D, (y * x).trace = 0) → x = 0) : IsSemisimpleRing D := by
  have := IsArtinianRing.of_finite F D
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := D)
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun x hx =>
    Subtype.ext (h x x.2 fun y hy => (isNilpotent_trace_of_isNilpotent ⟨k, ?_⟩).eq_zero))
  have := Ideal.pow_mem_pow (Ideal.mul_mem_left _ ⟨y, hy⟩ hx) k
  rw [hk] at this
  exact congrArg Subtype.val ((Submodule.mem_bot _).1 this)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable (Ω) in
def endomorphisms : Subalgebra ℤ (Matrix (Fin (g + g)) (Fin (g + g)) ℤ) where
  carrier := {φ | IsHom Ω Ω φ}
  mul_mem' := isHom_mul
  add_mem' := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A + B, by
    rw [Matrix.map_add _ Int.cast_add, Matrix.mul_add, hA, hB, Matrix.add_mul]⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isHom_smul ⟨1, by simp⟩ c

theorem exists_projector [CharZero F] (hΩ : IsPeriodMatrix Ω) :
    letI D := Submodule.span F ((Matrix.map · (Int.cast : ℤ → F)) '' {φ | IsHom Ω Ω φ})
    ∀ u ∈ D, ∃ v, u * v ∈ D ∧ u * v * u = u := by
  let M := (endomorphisms Ω).toSubmonoid.map (Int.castRingHom F).mapMatrix
  let D := Algebra.adjoin F (M : Set (Matrix (Fin (g + g)) (Fin (g + g)) F))
  have hD : Subalgebra.toSubmodule D =
      Submodule.span F ((Matrix.map · (Int.cast : ℤ → F)) '' {φ | IsHom Ω Ω φ}) := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    rfl
  have : IsSemisimpleRing D := isSemisimpleRing_of_trace fun x hx h => by
    refine eq_zero_of_trace_mul (posDef_riemannForm_mul hΩ) (fun φ hφ => ?_) (hD.le hx)
      fun ψ hψ => h _ (Algebra.subset_adjoin ⟨ψ, hψ, rfl⟩)
    refine ⟨_, isHom_adjoint hΩ hΩ hφ, ?_⟩
    rw [mul_assoc, ← (isHom_iff hΩ hΩ).1 (isHom_adjoint hΩ hΩ hφ)]
    simp only [intCast_mul, transpose_map, riemannForm_map]
    simp [riemannForm_transpose, ← mul_assoc, riemannForm_mul_self]
  rw [← hD]
  intro u hu
  lift u to D using hu
  obtain ⟨e, he, h⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {u})
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 (h.ge (Ideal.mem_span_singleton_self e))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (h.le (Ideal.mem_span_singleton_self u))
  have : u * v * u = u := by rw [mul_assoc, hv, ← hw, mul_assoc, he.eq]
  exact ⟨v, (u * v).2, congrArg Subtype.val this⟩

end MainClauses.AnabelianReciprocity.ProP.Motives.Semisimple
