import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.FixedCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
section
variable {F F' : Type} [Field F] [Field F']
def threePointInvariant (x : F) : F := (x ^ 2 - x + 1) ^ 3 / (x * (1 - x)) ^ 2
theorem map_threePointInvariant (φ : F →+* F') (x : F) : φ (threePointInvariant x) = threePointInvariant (φ x) := by simp [threePointInvariant]
theorem y2_map (φ : F →+* F') (c : Fin 3 → F) : φ (cr c) = cr (φ ∘ c) := by simp [cr]
theorem y2_map' (φ : F →+* F') (x : F) (σ : Fin 3 → Fin 3) : φ (cr (![0, 1, x] ∘ σ)) = cr (![0, 1, φ x] ∘ σ) := by
  rw [y2_map, ← Function.comp_assoc]
  congr 2
  ext i; fin_cases i <;> simp
theorem y2_id (x : F) : cr ![0, 1, x] = x := by simp [cr]
theorem crossRatio_normalised_comp {c : Fin 3 → F} (h : c.Injective) (σ : Fin 3 → Fin 3) : cr (![0, 1, cr c] ∘ σ) = cr (c ∘ σ) := by
  have n : c 1 - c 0 ≠ 0 := sub_ne_zero.2 (h.ne (by decide))
  have e : ∀ i, ![0, 1, cr c] i = (c i - c 0) / (c 1 - c 0) := fun i => by fin_cases i <;> simp [cr, n]
  rw [funext e]
  simp only [cr, Function.comp, ← sub_div, sub_sub_sub_cancel_right, div_div_div_cancel_right₀ n]
theorem y2_inj {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) : Function.Injective ![0, 1, x] := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h0.symm, h1.symm]
theorem y2_ne {c : Fin 3 → F} (h : c.Injective) : cr c ≠ 0 ∧ cr c ≠ 1 :=
  have n : c 1 - c 0 ≠ 0 := sub_ne_zero.2 (h.ne (by decide))
  ⟨div_ne_zero (sub_ne_zero.2 (h.ne (by decide))) n, fun o => h.ne (by decide) (sub_left_injective ((div_eq_one_iff_eq n).1 o))⟩
theorem threePointInvariant_crossRatio {c : Fin 3 → F} (h : c.Injective) : threePointInvariant (cr c) = (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - c 0 * c 1 - c 0 * c 2 - c 1 * c 2) ^ 3 / ((c 1 - c 0) * (c 2 - c 0) * (c 1 - c 2)) ^ 2 := by
  have n : c 1 - c 0 ≠ 0 := sub_ne_zero.2 (h.ne (by decide))
  have n' : c 2 - c 0 ≠ 0 := sub_ne_zero.2 (h.ne (by decide))
  have n'' : c 1 - c 2 ≠ 0 := sub_ne_zero.2 (h.ne (by decide))
  rw [threePointInvariant, cr, one_sub_div n, sub_sub_sub_cancel_right]
  field_simp
  ring
theorem y2_J {c : Fin 3 → F} (h : c.Injective) (σ : Equiv.Perm (Fin 3)) : threePointInvariant (cr (c ∘ σ)) = threePointInvariant (cr c) := by
  rw [threePointInvariant_crossRatio h, threePointInvariant_crossRatio (h.comp σ.injective)]
  have k : ∀ σ : Equiv.Perm (Fin 3), (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by decide
  rcases k σ with a | a | a | a | a | a <;> simp only [Function.comp, a.1, a.2.1, a.2.2] <;> congr 1 <;> ring
theorem y2_mem (E : Subfield F) {x y : F} (m : x ∈ E) (x0 : x ≠ 0) (x1 : x ≠ 1) (y0 : y ≠ 0) (y1 : y ≠ 1) (h : threePointInvariant y = threePointInvariant x) : y ∈ E := by
  have x2 := sub_ne_zero.2 x1.symm
  rw [threePointInvariant, threePointInvariant, div_eq_div_iff (pow_ne_zero _ (mul_ne_zero y0 (sub_ne_zero.2 y1.symm))) (pow_ne_zero _ (mul_ne_zero x0 x2))] at h
  have e : (y * 1 - x) * (y * 1 - (1 - x)) * (y * x - 1) * (y * (1 - x) - 1) * (y * x - -(1 - x)) * (y * (1 - x) - -x) = 0 := by linear_combination h
  have k : ∀ u ∈ E, u ≠ 0 → ∀ v ∈ E, y * u - v = 0 → y ∈ E := fun u a b v c d => eq_div_of_mul_eq b (sub_eq_zero.1 d) ▸ div_mem c a
  have m' := sub_mem E.one_mem m
  simp only [mul_eq_zero] at e
  rcases e with ((((e | e) | e) | e) | e) | e
  exacts [k _ E.one_mem one_ne_zero _ m e, k _ E.one_mem one_ne_zero _ m' e, k _ m x0 _ E.one_mem e, k _ m' x2 _ E.one_mem e, k _ m x0 _ (neg_mem m') e, k _ m' x2 _ (neg_mem m) e]
theorem y2_val (V : ValuationSubring F) {c d : Fin 3 → F} (h : ∀ i, V.valuation (c i - d i) < 1) (a : V.valuation (d 2 - d 0) ≤ 1) (b : V.valuation (d 1 - d 0) = 1) : V.valuation (cr c - cr d) < 1 := by
  have k : ∀ i, V.valuation (c i - c 0 - (d i - d 0)) < 1 := fun i => by
    rw [sub_sub_sub_comm]; exact V.valuation.map_sub_lt (h i) (h 0)
  have b' : V.valuation (c 1 - c 0) = 1 := by
    rw [← sub_add_cancel (c 1 - c 0) (d 1 - d 0), V.valuation.map_add_eq_of_lt_right ((k 1).trans_eq b.symm), b]
  have n : ∀ {z}, V.valuation z = 1 → z ≠ 0 := fun o e => by simp [e] at o
  rw [cr, cr, div_sub_div _ _ (n b') (n b), map_div₀, map_mul, b, b', mul_one, div_one,
    show _ - _ = (c 2 - c 0 - (d 2 - d 0)) * (d 1 - d 0) - (c 1 - c 0 - (d 1 - d 0)) * (d 2 - d 0) by ring]
  refine V.valuation.map_sub_lt ?_ ?_ <;> rw [map_mul]
  · rw [b, mul_one]; exact k 2
  · exact (mul_le_of_le_one_right' a).trans_lt (k 1)
end
variable (k : Type) [Field k]
theorem y2_t : tt k ≠ 0 ∧ tt k ≠ 1 := ⟨fun o => (transcendental_and_isAlgebraic_coordinate k).1 (o ▸ isAlgebraic_zero), fun o => (transcendental_and_isAlgebraic_coordinate k).1 (o ▸ isAlgebraic_one)⟩
theorem y2_alg : Algebra.IsAlgebraic k⟮jj k⟯ (RatFuncAlgebraicClosure₃ k) := by
  have := (transcendental_and_isAlgebraic_coordinate k).2
  refine SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure k⟮tt k⟯ fun x => (adjoin_simple_le_iff (K := (algebraicClosure k⟮jj k⟯ (RatFuncAlgebraicClosure₃ k)).restrictScalars k)).2 (mem_algebraicClosure_iff.2
    ⟨(X ^ 2 - X + 1) ^ 3 - C (AdjoinSimple.gen k (jj k)) * (X * (1 - X)) ^ 2, fun o => by simpa using congrArg (eval 0) o, ?_⟩) x.2
  simp only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X, aeval_C, AdjoinSimple.algebraMap_gen]
  rw [jj, div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (y2_t k).1 (sub_ne_zero.2 (y2_t k).2.symm))), sub_self]
variable {k}
theorem y2_up (u : Au k) : ∃ b : CubicJLineGaloisGroup k, ∀ z, b z = u z := exists_algEquiv_adjoin_eq_ringEquiv u.toRingEquiv (algEquiv_adjoin_fixes_gen_and_constants u).2 ((map_threePointInvariant u.toRingEquiv.toRingHom (tt k)).trans (congrArg threePointInvariant (algEquiv_adjoin_fixes_gen_and_constants u).1))
theorem cubicJLineGaloisGroup_apply_mem_adjoin (b : CubicJLineGaloisGroup k) : b (tt k) ∈ k⟮tt k⟯ := y2_mem k⟮tt k⟯.toSubfield (mem_adjoin_simple_self k _) (y2_t k).1 (y2_t k).2 ((map_ne_zero b).2 (y2_t k).1)
  ((map_ne_one_iff b b.injective).2 (y2_t k).2) ((map_threePointInvariant b.toRingEquiv.toRingHom (tt k)).symm.trans (algEquiv_adjoin_fixes_gen_and_constants b).1)
theorem exists_lineGaloisGroup_eq_conj (b c : CubicJLineGaloisGroup k) (h : c (tt k) = tt k) : ∃ v : Au k, ∀ z, (b * c * b⁻¹) z = v z := by
  obtain ⟨u, hu⟩ := exists_algEquiv_adjoin_eq_ringEquiv c.toRingEquiv (algEquiv_adjoin_fixes_gen_and_constants c).2 h
  refine (exists_algEquiv_adjoin_eq_ringEquiv (b * c * b⁻¹).toRingEquiv (algEquiv_adjoin_fixes_gen_and_constants _).2 ?_).imp fun v o z => (o z).symm
  exact (congrArg b ((hu _).symm.trans (u.commutes ⟨_, cubicJLineGaloisGroup_apply_mem_adjoin b⁻¹⟩))).trans (b.apply_symm_apply _)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
