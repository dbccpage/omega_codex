import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Polynomial
namespace IsResidueMap₂
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π)
include h
theorem hom_surjective : Function.Surjective h.hom := fun y => by
  obtain ⟨a, ha, e⟩ := h.sur y
  exact ⟨⟨a, ha⟩, e⟩
omit h in
theorem lift_poly (A : K[X]) (hA : ∀ i, A.coeff i ∈ O) : ∃ A₀ : O[X], A₀.map (algebraMap O K) = A :=
  (mem_lifts A).1 ((lifts_iff_coeff_lifts A).2 fun i => ⟨⟨_, hA i⟩, rfl⟩)
theorem g0_iff (c ρ : K) (u : RatFunc K) (u' : RatFunc k) : G0 O π c ρ u u' ↔ ∃ A B : O[X], B.map h.hom ≠ 0 ∧
    u * aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) (B.map (algebraMap O K)) = aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) (A.map (algebraMap O K)) ∧
    u' * algebraMap _ _ (B.map h.hom) = algebraMap _ _ (A.map h.hom) := by
  constructor
  · rintro ⟨A, B, A', B', hc, hB, e1, e2⟩
    obtain ⟨A, rfl⟩ := lift_poly A fun i => (hc i).1
    obtain ⟨B, rfl⟩ := lift_poly B fun i => (hc i).2.1
    obtain rfl : A' = A.map h.hom := by ext i; rw [(hc i).2.2.1, coeff_map, coeff_map]; rfl
    obtain rfl : B' = B.map h.hom := by ext i; rw [(hc i).2.2.2, coeff_map, coeff_map]; rfl
    exact ⟨A, B, hB, e1, e2⟩
  · rintro ⟨A, B, hB, e1, e2⟩
    refine ⟨_, _, _, _, fun i => ?_, hB, e1, e2⟩
    simp only [coeff_map]
    exact ⟨(A.coeff i).2, (B.coeff i).2, rfl, rfl⟩
variable {c ρ : K} {u w : RatFunc K} {u' w' : RatFunc k}
theorem g0_add (hu : G0 O π c ρ u u') (hw : G0 O π c ρ w w') : G0 O π c ρ (u + w) (u' + w') := by
  rw [h.g0_iff] at *
  obtain ⟨A, B, hB, e1, e2⟩ := hu
  obtain ⟨A1, B1, hB1, e3, e4⟩ := hw
  refine ⟨A * B1 + A1 * B, B * B1, by rw [Polynomial.map_mul]; exact mul_ne_zero hB hB1, ?_, ?_⟩
  · simp only [Polynomial.map_mul, Polynomial.map_add, map_mul, map_add, ← e1, ← e3]; ring
  · simp only [Polynomial.map_mul, Polynomial.map_add, map_mul, map_add, ← e2, ← e4]; ring
theorem g0_mul (hu : G0 O π c ρ u u') (hw : G0 O π c ρ w w') : G0 O π c ρ (u * w) (u' * w') := by
  rw [h.g0_iff] at *
  obtain ⟨A, B, hB, e1, e2⟩ := hu
  obtain ⟨A1, B1, hB1, e3, e4⟩ := hw
  refine ⟨A * A1, B * B1, by rw [Polynomial.map_mul]; exact mul_ne_zero hB hB1, ?_, ?_⟩
  · simp only [Polynomial.map_mul, map_mul, ← e1, ← e3]; ring
  · simp only [Polynomial.map_mul, map_mul, ← e2, ← e4]; ring
theorem g0_poly (A : O[X]) : G0 O π c ρ (aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) (A.map (algebraMap O K))) (algebraMap _ _ (A.map h.hom)) :=
  (h.g0_iff _ _ _ _).2 ⟨A, 1, by simp, by simp only [Polynomial.map_one, map_one, mul_one], by simp only [Polynomial.map_one, map_one, mul_one]⟩
theorem g0_C {a : K} (ha : a ∈ O) : G0 O π c ρ (RatFunc.C a) (RatFunc.C (π a)) := by
  have := h.g0_poly (c := c) (ρ := ρ) (C ⟨a, ha⟩)
  rw [map_C, map_C, aeval_C, RatFunc.algebraMap_C] at this
  exact this
theorem g0_zero : G0 O π c ρ 0 0 := by simpa [h.zero] using h.g0_C (c := c) (ρ := ρ) O.zero_mem
theorem g0_neg (hu : G0 O π c ρ u u') : G0 O π c ρ (-u) (-u') := by
  simpa [h.neg O.one_mem, h.one] using h.g0_mul (h.g0_C (neg_mem O.one_mem)) hu
theorem g0_sub (hu : G0 O π c ρ u u') (hw : G0 O π c ρ w w') : G0 O π c ρ (u - w) (u' - w') := by
  simpa [sub_eq_add_neg] using h.g0_add hu (h.g0_neg hw)
omit h in
theorem aeval_t_injective (c : K) (hρ : ρ ≠ 0) : Function.Injective (aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) : K[X] →ₐ[K] RatFunc K) := by
  have e : (RatFunc.X - RatFunc.C c) / RatFunc.C ρ = algebraMap K[X] (RatFunc K) (C ρ⁻¹ * X + C (-(ρ⁻¹ * c))) := by
    simp only [map_add, map_mul, map_neg, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_inv₀]; ring
  intro A B hAB
  rw [e, aeval_algebraMap_apply, aeval_algebraMap_apply] at hAB
  have h2 := IsFractionRing.injective K[X] (RatFunc K) hAB
  let _ : Invertible ρ⁻¹ := invertibleOfNonzero (inv_ne_zero hρ)
  exact (algEquivCMulXAddC ρ⁻¹ (-(ρ⁻¹ * c))).injective h2
theorem g0_uniq (hρ : ρ ≠ 0) (hu : G0 O π c ρ u u') (hw : G0 O π c ρ u w') : u' = w' := by
  have := h.g0_sub hu hw
  rw [sub_self, h.g0_iff] at this
  obtain ⟨A, B, hB, e1, e2⟩ := this
  have hA : A.map (algebraMap O K) = 0 := aeval_t_injective c hρ (by rw [← e1, zero_mul, map_zero])
  obtain rfl : A = 0 := (Polynomial.map_eq_zero_iff Subtype.val_injective).1 hA
  rw [Polynomial.map_zero, map_zero, mul_eq_zero] at e2
  exact sub_eq_zero.1 (e2.resolve_right fun e => hB (IsFractionRing.injective k[X] (RatFunc k) (by rw [e, map_zero])))
theorem g0_inv (hρ : ρ ≠ 0) (hu : G0 O π c ρ u u') (h0 : u' ≠ 0) : G0 O π c ρ u⁻¹ u'⁻¹ := by
  have hu0 : u ≠ 0 := fun e => h0 (h.g0_uniq hρ (e ▸ hu) h.g0_zero)
  rw [h.g0_iff] at *
  obtain ⟨A, B, hB, e1, e2⟩ := hu
  refine ⟨B, A, fun e => ?_, by rw [← e1, inv_mul_cancel_left₀ hu0], by rw [← e2, inv_mul_cancel_left₀ h0]⟩
  rw [e, map_zero, mul_eq_zero] at e2
  exact e2.elim h0 fun e => hB (IsFractionRing.injective k[X] (RatFunc k) (by rw [e, map_zero]))
theorem exists_G0_of_ne_zero (hρ : ρ ≠ 0) (u' : RatFunc k) : ∃ u, G0 O π c ρ u u' := by
  obtain ⟨A, hA⟩ := map_surjective _ h.hom_surjective u'.num
  obtain ⟨B, hB⟩ := map_surjective _ h.hom_surjective u'.denom
  have := h.g0_mul (h.g0_poly (c := c) (ρ := ρ) A) (h.g0_inv hρ (h.g0_poly B) (by rw [hB]; exact RatFunc.algebraMap_ne_zero u'.denom_ne_zero))
  rw [hA, hB, ← div_eq_mul_inv (algebraMap _ _ _), RatFunc.num_div_denom] at this
  exact ⟨_, this⟩
end IsResidueMap₂
namespace IsResidueMap₂
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) {c ρ : K}
theorem scale_fam (O : ValuationSubring K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ ∀ j ∈ s, f j / f i ∈ O := by
  obtain ⟨i0, hi0, h0⟩ := hf
  obtain ⟨i, hi, hm⟩ := s.exists_max_image (fun i => O.valuation (f i)) ⟨i0, hi0⟩
  have hne : f i ≠ 0 := fun e => by
    have := hm i0 hi0
    rw [e, map_zero, le_zero_iff, map_eq_zero] at this
    exact h0 this
  refine ⟨i, hi, hne, fun j hj => (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hm j hj) zero_le
theorem aeval_t_surj (c : K) (hρ : ρ ≠ 0) (A : K[X]) : ∃ B : K[X], aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) B = algebraMap K[X] (RatFunc K) A := by
  refine ⟨A.comp (C ρ * X + C c), ?_⟩
  have h1 : (RatFunc.C ρ : RatFunc K) ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have e : aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ : RatFunc K) (C ρ * X + C c) = algebraMap K[X] (RatFunc K) X := by
    simp only [map_add, map_mul, aeval_C, aeval_X, RatFunc.algebraMap_eq_C, RatFunc.algebraMap_X]
    field_simp
    ring
  rw [aeval_comp, e, aeval_algebraMap_apply, aeval_X_left_apply]
include h
theorem scale_poly (A : K[X]) (hA : A ≠ 0) : ∃ a : K, a ≠ 0 ∧ ∃ A₀ : O[X], A₀.map h.hom ≠ 0 ∧ A₀.map (algebraMap O K) = C a * A := by
  obtain ⟨i, -, h0, hi⟩ := scale_fam O A.support A.coeff ⟨A.natDegree, natDegree_mem_support_of_nonzero hA, leadingCoeff_ne_zero.2 hA⟩
  obtain ⟨A₀, e⟩ := lift_poly (O := O) (C (A.coeff i)⁻¹ * A) fun j => by
    rw [coeff_C_mul, inv_mul_eq_div]
    by_cases hj : j ∈ A.support
    · exact hi j hj
    · rw [notMem_support_iff.1 hj, zero_div]; exact O.zero_mem
  refine ⟨_, inv_ne_zero h0, A₀, fun e0 => ?_, e⟩
  have e1 := congrArg (coeff · i) e
  have e2 := congrArg (coeff · i) e0
  simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ h0, coeff_zero, hom_apply] at e1 e2
  have e3 : ((A₀.coeff i : O) : K) = 1 := e1
  rw [e3, h.one] at e2
  exact one_ne_zero e2
theorem g0_scale (c : K) (hρ : ρ ≠ 0) {u : RatFunc K} (hu : u ≠ 0) : ∃ a : K, a ≠ 0 ∧ ∃ u' : RatFunc k, u' ≠ 0 ∧ G0 O π c ρ (RatFunc.C a * u) u' := by
  have key : ∀ A : K[X], A ≠ 0 → ∃ a : K, a ≠ 0 ∧ ∃ u' : RatFunc k, u' ≠ 0 ∧ G0 O π c ρ (RatFunc.C a * algebraMap _ _ A) u' := fun A hA => by
    obtain ⟨B, hB⟩ := aeval_t_surj c hρ A
    obtain ⟨a, ha, A₀, h0, e⟩ := h.scale_poly B fun e => RatFunc.algebraMap_ne_zero hA (by rw [← hB, e, map_zero])
    have := h.g0_poly (c := c) (ρ := ρ) A₀
    rw [e, map_mul, aeval_C, hB] at this
    exact ⟨a, ha, _, RatFunc.algebraMap_ne_zero h0, this⟩
  obtain ⟨a, ha, x, hx, e1⟩ := key _ (RatFunc.num_ne_zero hu)
  obtain ⟨b, hb, y, hy, e2⟩ := key _ u.denom_ne_zero
  refine ⟨a / b, div_ne_zero ha hb, x * y⁻¹, mul_ne_zero hx (inv_ne_zero hy), ?_⟩
  have := h.g0_mul e1 (h.g0_inv hρ e2 hy)
  rwa [← div_eq_mul_inv, mul_div_mul_comm, RatFunc.num_div_denom, ← map_div₀] at this
theorem g0_C_mem (hρ : ρ ≠ 0) {a : K} {u' : RatFunc k} (ha : G0 O π c ρ (RatFunc.C a) u') : a ∈ O := by
  by_contra hn
  have hi := (O.mem_or_inv_mem a).resolve_left hn
  have a0 : a ≠ 0 := fun e => hn (e ▸ O.zero_mem)
  have p0 : π a⁻¹ = 0 := by
    by_contra p
    exact hn (by simpa using (h.inv hi p).1)
  have := h.g0_mul ha (h.g0_C hi)
  rw [← map_mul, mul_inv_cancel₀ a0, p0, map_zero, mul_zero] at this
  have e := h.g0_uniq hρ this (h.g0_C O.one_mem)
  rw [h.one, map_one] at e
  exact zero_ne_one e
end IsResidueMap₂
end ProPGrothendieck.NodalCurveReduction
