import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.SerreDuality

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open IntermediateField WithZero Module
open Finsupp (single)

section pullback
variable {k F E : Type*} [Field k] [Field F] [Algebra k F] [IsFunctionField k F] [Field E]
  [Algebra k E] [IsFunctionField k E]

def Divisor.pullback (φ : F →ₐ[k] E) : Divisor k F →+ Divisor k E :=
  .mk' (fun D => .ofSupportFinite (fun w => w.ramificationIndex φ * D (w.comap φ)) <|
      (D.hasFiniteSupport.preimage' fun v _ => v.finite_fibre φ).subset fun _ => right_ne_zero_of_mul)
    fun _ _ => Finsupp.ext fun _ => mul_add _ _ _

@[simp] theorem Divisor.pullback_apply (φ : F →ₐ[k] E) (D : Divisor k F) (w : Place k E) :
    pullback φ D w = w.ramificationIndex φ * D (w.comap φ) := rfl

theorem Divisor.degree_pullback [IsAlgClosed k] [Algebra F E] [IsScalarTower k F E] (D : Divisor k F) :
    (pullback (IsScalarTower.toAlgHom k F E) D).degree = finrank F E * D.degree := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single v n =>
    rw [Finsupp.degree_single, ← sum_ramificationIndex v, Nat.cast_sum, Finset.sum_mul]
    refine (Finsupp.sum_of_support_subset _ (fun w => ?_) (fun _ m => m) fun _ _ => rfl).trans
      (Finset.sum_congr rfl (by simp +contextual))
    simp +contextual [Finsupp.single_apply]

end pullback

variable {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [IsFunctionField k F] {x : F}

omit [CharZero k] in
variable (k F) in
theorem finrank_sections_zero : finrank k (sections (0 : Divisor k F)) = 1 := by
  rw [sections_zero, Submodule.one_eq_span, finrank_span_singleton one_ne_zero]

private theorem finrank_sections_sub (hx : Transcendental k x) (D : Divisor k F) :
    finrank k (sections (canonicalDivisor k x - D)) = arithmeticGenus k F - D.defect := by
  rw [← finrank_weilDifferentials, weilDifferentials_eq_map hx,
    (Submodule.equivMapOfInjective _ (residuePairing_injective hx) _).finrank_eq]

variable (k F) in
theorem arithmeticGenus_eq : arithmeticGenus k F = genus k F := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  rw [← finrank_sections_canonicalDivisor hx, ← sub_zero (canonicalDivisor k x),
    finrank_sections_sub hx]
  simp [Divisor.defect, finrank_sections_zero]

theorem riemannRoch (hx : Transcendental k x) (D : Divisor k F) :
    (finrank k (sections D) : ℤ) - finrank k (sections (canonicalDivisor k x - D)) =
      D.degree + 1 - genus k F := by
  rw [finrank_sections_sub hx, arithmeticGenus_eq, Divisor.defect]
  ring

theorem degree_canonicalDivisor (hx : Transcendental k x) :
    (canonicalDivisor k x).degree = 2 * genus k F - 2 := by
  have := riemannRoch hx (canonicalDivisor k x)
  rw [sub_self, finrank_sections_zero, finrank_sections_canonicalDivisor hx] at this
  omega

theorem finrank_sections_of_lt {D : Divisor k F} (h : 2 * (genus k F : ℤ) - 2 < D.degree) :
    (finrank k (sections D) : ℤ) = D.degree + 1 - genus k F := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  rw [← riemannRoch hx, sections_eq_bot (D := _ - D) (by simpa [degree_canonicalDivisor hx])]
  simp

omit [IsAlgClosed k] [CharZero k] in
theorem exists_mem_sections_of_finrank_lt {D : Divisor k F} {v : Place k F}
    (h : finrank k (sections (D - single v 1)) < finrank k (sections D)) :
    ∃ f ∈ sections D, v.valuation f = exp (D v) := by
  have := sections_lt_sections_add_single (D := D - single v 1) (v := v)
  rw [sub_add_cancel, Finsupp.sub_apply, Finsupp.single_eq_same, sub_add_cancel] at this
  exact this.1 (Submodule.lt_of_le_of_finrank_lt_finrank (sections_mono (by simp)) h)

theorem exists_mem_sections_valuation_eq {D : Divisor k F} (h : 2 * (genus k F : ℤ) ≤ D.degree)
    (v : Place k F) : ∃ f ∈ sections D, v.valuation f = exp (D v) := by
  have h₁ := finrank_sections_of_lt (D := D)
  have h₂ := finrank_sections_of_lt (D := D - single v 1)
  rw [map_sub, Finsupp.degree_single] at h₂
  exact exists_mem_sections_of_finrank_lt (by omega)

theorem exists_mem_sections_canonicalDivisor (hg : 1 ≤ genus k F) (hx : Transcendental k x)
    (v : Place k F) :
    ∃ f ∈ sections (canonicalDivisor k x), v.valuation f = exp (canonicalDivisor k x v) := by
  refine exists_mem_sections_of_finrank_lt (lt_of_not_ge fun h => ?_)
  have h₁ := riemannRoch hx (single v 1)
  rw [Finsupp.degree_single, ← finrank_sections_canonicalDivisor hx] at h₁
  obtain ⟨f, hf, hv⟩ := exists_mem_sections_of_finrank_lt (D := single v 1) (v := v)
    (by rw [sub_self, finrank_sections_zero]; omega)
  have hK := Submodule.eq_of_le_of_finrank_le (sections_mono (by simp)) h
  obtain ⟨⟨u, hu⟩, h0⟩ := finrank_pos_iff_exists_ne_zero.1
    (hg.trans (finrank_sections_canonicalDivisor hx).ge)
  replace h0 : u ≠ 0 := by simpa using h0
  have key (n : ℕ) : u * f ^ n ∈ sections (canonicalDivisor k x) := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [pow_succ, mul_assoc] using mul_mem_sections (hK.ge ih) hf
  obtain ⟨n, hn⟩ := exists_nat_gt (v.ord u + canonicalDivisor k x v)
  have := key n v
  rw [map_mul, map_pow, hv, v.valuation_eq_exp h0, ← exp_nsmul, ← exp_add, exp_le_exp,
    Finsupp.single_eq_same, nsmul_one] at this
  omega

variable (k F) in
theorem riemannHurwitz (E : Type*) [Field E] [Algebra k E] [IsFunctionField k E] [Algebra F E]
    [IsScalarTower k F E] :
    ∃ R : Divisor k E, (∀ w, R w = w.ramificationIndex (IsScalarTower.toAlgHom k F E) - 1) ∧
      2 * (genus k E : ℤ) - 2 = finrank F E * (2 * genus k F - 2) + R.degree := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  let φ := IsScalarTower.toAlgHom k F E
  have hy : Transcendental k (φ x) := (transcendental_algebraMap_iff φ.injective).2 hx
  refine ⟨canonicalDivisor k (φ x) - Divisor.pullback φ (canonicalDivisor k x), fun w => ?_, ?_⟩
  · rw [Finsupp.sub_apply, Divisor.pullback_apply]
    linear_combination canonicalDivisor_map φ hx w
  · rw [map_sub, Divisor.degree_pullback, degree_canonicalDivisor hx, degree_canonicalDivisor hy]
    ring

end MainClauses.AnabelianReciprocity.Forms.Rigidity
