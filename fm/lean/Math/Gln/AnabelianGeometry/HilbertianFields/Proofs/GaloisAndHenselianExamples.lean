import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.GaloisAndHenselianExamples
open IntermediateField
variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem exists_intermediateField_equalizer (φ ψ : E ≃ₐ[K] E) : ∃ F : IntermediateField K E, ∀ x, x ∈ F ↔ φ x = ψ x :=
  ⟨(AlgHom.equalizer (φ : E →ₐ[K] E) (ψ : E →ₐ[K] E)).toIntermediateField fun x (h : φ x = ψ x) =>
    show φ x⁻¹ = ψ x⁻¹ by rw [map_inv₀, map_inv₀, h], fun _ => Iff.rfl⟩

theorem exists_map_eq_pow_of_isOfFinOrder (φ : E ≃ₐ[K] E) {a : E} (h : IsOfFinOrder a) : ∃ i : ℕ, φ a = a ^ i := by
  have : NeZero (orderOf a) := ⟨h.orderOf_pos.ne'⟩
  obtain ⟨i, -, e⟩ := (IsPrimitiveRoot.orderOf a).eq_pow_of_pow_eq_one (ξ := φ a) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  exact ⟨i, e.symm⟩

theorem smul_comm_on_adjoin_rootsOfUnity (f c : E ≃ₐ[K] E) {x : E} (h : x ∈ adjoin K {a : E | IsOfFinOrder a}) : (f * (c * 1)) • x = (c * 1 * f) • x := by
  obtain ⟨F, hF⟩ := exists_intermediateField_equalizer (f * c) (c * f)
  rw [mul_one]
  refine (hF x).1 (adjoin_le_iff.2 (fun a ha => (hF a).2 ?_) h)
  obtain ⟨i, hi⟩ := exists_map_eq_pow_of_isOfFinOrder f ha
  obtain ⟨j, hj⟩ := exists_map_eq_pow_of_isOfFinOrder c ha
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hi, hj, map_pow, map_pow, hi, hj, ← pow_mul, ← pow_mul, mul_comm]

theorem exists_mem_fixingSubgroup_smul_ne [IsGalois K E] (L : IntermediateField K E) {i : E} (h : i ∉ L) : ∃ b ∈ L.fixingSubgroup, b • i ≠ i := by
  by_contra n
  apply h
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact fun b => by_contra fun x => n ⟨b, b.2, x⟩

theorem fixingSubgroup_normal_of_isGalois₂ [IsGalois K E] (L : IntermediateField K E) (h : IsGalois K L) : L.fixingSubgroup.Normal :=
  (InfiniteGalois.normal_iff_isGalois L).2 h

theorem smul_eq_on_sup_adjoin_sqrt_neg_one (L : IntermediateField K E) {i : E} (hi : i ^ 2 = -1) {b : E ≃ₐ[K] E} (hb : b ∈ L.fixingSubgroup) (e : b • i = i) :
    ∀ x ∈ L ⊔ adjoin K {a : E | a ^ 2 = -1}, b • x = x := by
  obtain ⟨F, hF⟩ := exists_intermediateField_equalizer b 1
  have m : i ∈ F := (hF i).2 e
  refine fun x hx => (hF x).1 (sup_le (fun y hy => (hF y).2 (hb ⟨y, hy⟩)) (adjoin_le_iff.2 fun a ha => ?_) hx)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (ha.trans hi.symm) with r | r <;> rw [r]
  exacts [m, F.neg_mem m]

theorem isSquare_solvableByRad [IsAlgClosed E] (a : solvableByRad K E) : IsSquare a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self (a : E)
  have m : b ^ 2 ∈ solvableByRad K E := by rw [pow_two, ← hb]; exact a.2
  exact ⟨⟨b, solvableByRad.rad_mem two_ne_zero m⟩, Subtype.ext hb⟩

theorem real_isSquare_one_add_sq (a : ℝ) : IsSquare (1 + a ^ 2) := ⟨_, (Real.mul_self_sqrt (by positivity)).symm⟩

theorem isGalois_rat_algebraicClosure₃ : IsGalois ℚ (AlgebraicClosure ℚ) := inferInstance

theorem henselianRing_padicInt_and_not_isField (p : ℕ) [Fact p.Prime] : HenselianRing ℤ_[p] (IsLocalRing.maximalIdeal ℤ_[p]) ∧ ¬ IsField ℤ_[p] :=
  ⟨inferInstance, IsDiscreteValuationRing.not_isField _⟩

theorem henselianRing_powerSeries_and_not_isField (k : Type) [Field k] :
    HenselianRing (PowerSeries k) (IsLocalRing.maximalIdeal (PowerSeries k)) ∧ ¬ IsField (PowerSeries k) := by
  refine ⟨?_, IsDiscreteValuationRing.not_isField _⟩
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

example (k : Type) [Field k] : IsFractionRing (PowerSeries k) (LaurentSeries k) := inferInstance
example (k : Type) [Field k] : ValuationRing (PowerSeries k) := inferInstance
end HilbertianFields.HilbertianProofs.GaloisAndHenselianExamples
