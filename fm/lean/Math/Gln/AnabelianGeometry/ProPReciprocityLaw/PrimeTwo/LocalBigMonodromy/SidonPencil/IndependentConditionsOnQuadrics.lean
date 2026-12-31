import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Hyperelliptic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Pencil
open IntermediateField Module WithZero Forms.Rigidity Density
open Finsupp (single)

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsFunctionField k F] {x y : F}

theorem three_le_degree (hF : ¬ IsHyperelliptic k F) (hx : Transcendental k x) :
    3 ≤ (principalDivisor k x)⁻.degree := by
  have := IsFunctionField.finiteDimensional_adjoin hx
  have pos := finrank_pos (R := k⟮x⟯) (M := F)
  have square : (principalDivisor k (x ^ 2))⁻ = (principalDivisor k x)⁻ + (principalDivisor k x)⁻ := by
    ext v
    simp only [Finsupp.add_apply, negPart_principalDivisor_apply, v.ord_pow]
    omega
  have h₁ := degree_negPart_principalDivisor hx
  have h₂ := degree_negPart_principalDivisor (hx.pow two_pos)
  rw [square, map_add] at h₂
  have := not_exists.1 hF x
  have := not_exists.1 hF (x ^ 2)
  omega

variable [CharZero k]

theorem genus_le_four (hx : Transcendental k x) (dx : (principalDivisor k x)⁻.degree = 3)
    (dy : (principalDivisor k y)⁻.degree = 3) (hy : y ∉ k⟮x⟯) : genus k F ≤ 4 := by
  have := IsFunctionField.finiteDimensional_adjoin hx
  have three : finrank k⟮x⟯ F = 3 := by have := degree_negPart_principalDivisor hx; omega
  have cubic : (minpoly k⟮x⟯ y).natDegree = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1 (three ▸ minpoly.degree_dvd (.of_finite k⟮x⟯ y))).resolve_left fun h => by
      obtain ⟨z, rfl⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hy z.2
  have powers : LinearIndependent k fun i : ℕ => AdjoinSimple.gen k x ^ i := by
    refine .of_comp k⟮x⟯.val.toLinearMap ?_
    simpa [Function.comp_def] using (Polynomial.basisMonomials k).linearIndependent.map_injOn
      (Polynomial.aeval x).toLinearMap (transcendental_iff_injective.1 hx).injOn
  let D := genus k F • (principalDivisor k x)⁻ + 2 • (principalDivisor k y)⁻
  have degree : D.degree = genus k F * 3 + 6 := by simp [D, dx, dy]
  have lower := (finrank_span_eq_card (linearIndependent_smul (powers.comp _ (Fin.val_injective (n := genus k F + 1)))
    (linearIndependent_pow (K := k⟮x⟯) y))).ge.trans <| Submodule.finrank_mono (t := sections D) <|
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun i =>
        mul_mem_sections (pow_mem_sections x i.1.is_le) (pow_mem_sections y (i := i.2) (by omega))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, cubic] at lower
  have := finrank_sections_of_lt (D := D) (by omega)
  omega

theorem exists_form_or_function (hx : Transcendental k x) {D : Divisor k F} {v : Place k F} (hD : 0 ≤ D)
    (hv : D v = 0) : (∃ a ∈ sections (canonicalDivisor k x - D), v.valuation a = exp (canonicalDivisor k x v)) ∨
      ∃ f, v.ord f = -1 ∧ (principalDivisor k f)⁻ ≤ D + single v 1 := by
  have h₁ := riemannRoch hx D
  have h₂ := riemannRoch hx (D + single v 1)
  rw [map_add, Finsupp.degree_single, ← sub_sub] at h₂
  by_cases h : finrank k (sections D) < finrank k (sections (D + single v 1))
  · obtain ⟨f, hf, e⟩ := exists_mem_sections_of_finrank_lt (D := D + single v 1) (v := v)
      (by rwa [add_sub_cancel_right])
    have pole : v.ord f = -1 := by simp [Place.ord, e, hv]
    refine .inr ⟨f, pole, sup_le (fun w => ?_) (add_nonneg hD (by simp))⟩
    exact neg_le_iff_add_nonneg'.2 ((mem_sections.1 hf).resolve_left (v.ne_zero_of_ord_ne_zero (by omega)) w)
  · exact .inl <| by
      simpa [hv] using exists_mem_sections_of_finrank_lt (D := canonicalDivisor k x - D) (v := v) (by omega)

variable (hF : ¬ IsHyperelliptic k F) (hx : Transcendental k x) {v w w₁ w₂ w₃ : Place k F}
include hF hx

theorem exists_form_of_ne (h : w ≠ v) :
    ∃ a ∈ sections (canonicalDivisor k x - single w 1), v.valuation a = exp (canonicalDivisor k x v) := by
  refine (exists_form_or_function hx (by simp) (by simp [h])).resolve_right fun ⟨f, pole, le⟩ => ?_
  have := three_le_degree hF (v.transcendental_of_ord_ne_zero (f := f) (by omega))
  have degree := Divisor.degree_nonneg (sub_nonneg.2 le)
  simp only [map_sub, map_add, Finsupp.degree_single] at degree
  omega

theorem exists_form_or_trigonal_function (h₁ : w₁ ≠ v) (h₂ : w₂ ≠ v) :
    (∃ a ∈ sections (canonicalDivisor k x - (single w₁ 1 + single w₂ 1)),
      v.valuation a = exp (canonicalDivisor k x v)) ∨
      ∃ f, v.ord f = -1 ∧ (principalDivisor k f)⁻ = single w₁ 1 + single w₂ 1 + single v 1 := by
  refine (exists_form_or_function hx (add_nonneg (by simp) (by simp)) (by simp [h₁, h₂])).imp_right
    fun ⟨f, pole, le⟩ => ⟨f, pole, (sub_eq_zero.1 (by_contra fun h => ?_)).symm⟩
  have := three_le_degree hF (v.transcendental_of_ord_ne_zero (f := f) (by omega))
  have degree : 0 < (single w₁ 1 + single w₂ 1 + single v 1 - (principalDivisor k f)⁻).degree := Finset.sum_pos
    (fun w hw => (sub_nonneg.2 le w).lt_of_ne' (Finsupp.mem_support_iff.1 hw)) (Finsupp.support_nonempty_iff.2 h)
  simp only [map_sub, map_add, Finsupp.degree_single] at degree
  omega

theorem exists_quadric (hg : 5 ≤ genus k F) (h₁ : w₁ ≠ v) (h₂ : w₂ ≠ v) (h₃ : w₃ ≠ v) :
    ∃ a b : sections (canonicalDivisor k x), v.valuation (a * b) = exp (2 * canonicalDivisor k x v) ∧
      ∀ w, w = w₁ ∨ w = w₂ ∨ w = w₃ → w.valuation (a * b) ≤ exp (2 * canonicalDivisor k x w - 1) := by
  classical
  by_contra none
  have key {D : Divisor k F} {u : Place k F} (hD : 0 ≤ D) (hu : u ≠ v)
      (h : ∀ w, w = w₁ ∨ w = w₂ ∨ w = w₃ → 1 ≤ D w + single u 1 w) :
      ¬ ∃ a ∈ sections (canonicalDivisor k x - D), v.valuation a = exp (canonicalDivisor k x v) := by
    rintro ⟨a, ha, ea⟩
    obtain ⟨b, hb, eb⟩ := exists_form_of_ne hF hx hu
    refine none ⟨⟨a, sections_mono (sub_le_self _ hD) ha⟩, ⟨b, sections_mono (by simp) hb⟩,
      by rw [map_mul, ea, eb, two_mul, exp_add], fun w hw => (mul_mem_sections ha hb w).trans (exp_le_exp.2 ?_)⟩
    have := h w hw
    simp only [Finsupp.add_apply, Finsupp.sub_apply]
    omega
  have ne : w₃ ≠ w₂ := fun e =>
    key (by simp) h₂ (by simp only [Finsupp.single_apply]; grind) (exists_form_of_ne hF hx h₁)
  obtain ⟨f, vf, hf⟩ := (exists_form_or_trigonal_function hF hx h₁ h₂).resolve_left <|
    key (add_nonneg (by simp) (by simp)) h₃ (by simp only [Finsupp.add_apply, Finsupp.single_apply]; grind)
  obtain ⟨y, vy, hy⟩ := (exists_form_or_trigonal_function hF hx h₁ h₃).resolve_left <|
    key (add_nonneg (by simp) (by simp)) h₂ (by simp only [Finsupp.add_apply, Finsupp.single_apply]; grind)
  refine hg.not_gt <| Nat.lt_succ_of_le <| genus_le_four (x := f) (y := y)
    (v.transcendental_of_ord_ne_zero (by omega)) (by simp [hf]) (by simp [hy]) fun mem => ?_
  obtain ⟨d, hd⟩ := exists_valuation_eq_zpow ℤᵐ⁰ (a := ⟨y, mem⟩)
    fun e => v.ne_zero_of_ord_ne_zero (f := y) (by omega) (congrArg Subtype.val e)
  have orders (w : Place k F) (hw : w.ord f < 0) : w.ord y = d * w.ord f := by
    have e : w.valuation y = _ := hd w.valuation (w.one_lt_valuation_iff.2 hw)
    simp [Place.ord, e]
  obtain rfl : d = 1 := by have := orders v; rw [vf] at this; omega
  have := orders w₂
  have ef := DFunLike.congr_fun hf w₂
  have ey := DFunLike.congr_fun hy w₂
  simp only [negPart_principalDivisor_apply, Finsupp.add_apply, Finsupp.single_apply, ne, h₂.symm, ↓reduceIte] at ef ey
  split_ifs at ef ey <;> omega

end MainClauses.AnabelianReciprocity.ProP.Two.Pencil
