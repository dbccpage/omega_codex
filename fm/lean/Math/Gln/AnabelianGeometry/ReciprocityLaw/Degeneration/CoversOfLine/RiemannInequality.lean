import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.GaussPoints
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Domination

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Connected
open Polynomial IntermediateField Domination

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t : Ω} {W : ValuationSubring Ω}

theorem aeval_unit (hW : ∀ c, algebraMap K Ω c ∈ W) (ht : W.valuation t < 1) {p : K[X]}
    (hp : ¬ X ∣ p) : W.valuation (aeval t p) = 1 := by
  have h := valuation_const hW (mt X_dvd_iff.2 hp)
  rw [← divX_mul_X_add p, map_add, map_mul, aeval_X, aeval_C, ← h]
  exact W.valuation.map_add_eq_of_lt_right (h ▸ mul_lt_one (aeval_mem hW (W.nonunits_subset ht) _) ht)

theorem exists_aeval_mul_mem {y : Ω} (hy : IsAlgebraic K⟮t⟯ y) : ∃ r : K[X], aeval t r ≠ 0 ∧
    ∀ W : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ W) → t ∈ W → aeval t r * y ∈ W := by
  have h (a : Algebra.adjoin K {t}) : ∃ r : K[X], aeval t r = a :=
    (Algebra.adjoin_singleton_eq_range_aeval K t).le a.2
  obtain ⟨d, hd, hi⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 hy).exists_integral_multiple
  obtain ⟨r, hr⟩ := h d
  refine ⟨r, by simpa [hr] using hd, fun W hW ht => hr ▸ mem_of_isIntegral hi fun a => ?_⟩
  obtain ⟨s, hs⟩ := h a
  exact show (a : Ω) ∈ W from hs ▸ aeval_mem hW ht s

variable (K t) in
def unobstructed : Submodule K Ω where
  carrier := {x | ∃ f, ∀ W : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ W) →
    (t⁻¹ ∈ W → f ∈ W) ∧ (W.valuation t < 1 → W.valuation (x - f) < 1)}
  zero_mem' := ⟨0, fun W _ => ⟨fun _ => W.zero_mem, by simp⟩⟩
  add_mem' := fun {x y} ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f + g, fun W hW =>
    ⟨fun h => add_mem ((hf W hW).1 h) ((hg W hW).1 h), fun h =>
      add_sub_add_comm x y f g ▸ W.valuation.map_add_lt ((hf W hW).2 h) ((hg W hW).2 h)⟩⟩
  smul_mem' := fun c x ⟨f, hf⟩ => ⟨algebraMap K Ω c * f, fun W hW =>
    ⟨fun h => mul_mem (hW c) ((hf W hW).1 h), fun h => by
      rw [Algebra.smul_def, ← mul_sub]
      exact mul_lt_one (hW c) ((hf W hW).2 h)⟩⟩

theorem exists_fg [Algebra.IsAlgebraic K⟮t⟯ Ω] (ht : t ≠ 0) (y : Ω) :
    ∃ S : Submodule K Ω, S.FG ∧ ∀ x ∈ K⟮t⟯, x * y ∈ S ⊔ unobstructed K t := by
  have hinv : K⟮t⁻¹⟯ = K⟮t⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K t)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self K t⁻¹)))
  have split (r : K[X]) (hr : aeval t r ≠ 0) : ∃ (n : ℕ) (s : K[X]), r = X ^ n * s ∧ ¬ X ∣ s :=
    ⟨_, by simpa using r.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (by rintro rfl; simp at hr) 0⟩
  obtain ⟨d, hd, hw⟩ := exists_aeval_mul_mem (K := K) (t := t⁻¹) (y := y)
    (by rw [hinv]; exact Algebra.IsAlgebraic.isAlgebraic y)
  have hdK : aeval t⁻¹ d ∈ K⟮t⟯ := hinv ▸ (mem_adjoin_simple_iff K _).2 ⟨d, 1, by simp⟩
  generalize hwy : aeval t⁻¹ d * y = w at hw
  obtain ⟨r, hr0, hrw⟩ := exists_aeval_mul_mem (Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) w)
  obtain ⟨n, r, rfl, hr⟩ := split r hr0
  let S := Submodule.span K ((t ^ · * w) '' Set.Iic n)
  have vanish (p s : K[X]) (hs : ¬ X ∣ s) :
      aeval t p * (aeval t s)⁻¹ * (t ^ n * w) * t ∈ S ⊔ unobstructed K t := by
    refine Submodule.mem_sup_right ⟨0, fun W hW => ⟨fun _ => W.zero_mem, fun h => ?_⟩⟩
    rw [sub_zero]
    refine mul_lt_one (mul_mem (mul_mem (aeval_mem hW (W.nonunits_subset h) p)
      (inv_mem_of_unit (aeval_unit hW h hs))) (W.mem_of_valuation_le_one _ ?_)) h
    simpa only [map_mul, map_pow, aeval_X, aeval_unit hW h hr, mul_one] using
      (W.valuation_le_one_iff _).2 (hrw W hW (W.nonunits_subset h))
  have laurent (p : K[X]) (m : ℕ) : aeval t p * (w / t ^ m) ∈ S ⊔ unobstructed K t := by
    rw [aeval_eq_sum_range, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    rcases le_total i m with h | h <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    · rw [show t ^ i * (w / t ^ (i + j)) = t⁻¹ ^ j * w by rw [inv_pow, pow_add]; field_simp]
      exact Submodule.mem_sup_right ⟨t⁻¹ ^ j * w, fun W hW =>
        ⟨fun h => mul_mem (pow_mem h j) (hw W hW h), by simp⟩⟩
    rw [show t ^ (m + j) * (w / t ^ m) = t ^ j * w by rw [pow_add]; field_simp]
    rcases le_or_gt j n with h | h
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, h, rfl⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    convert vanish (X ^ k) 1 (by simp [X_dvd_iff]) using 1
    simp only [map_pow, aeval_X, map_one]
    ring
  refine ⟨S, Submodule.fg_span ((Set.finite_Iic n).image _), fun x hx => ?_⟩
  obtain ⟨p, s, e⟩ := (mem_adjoin_simple_iff K _).1 (div_mem hx hdK)
  rw [(div_eq_iff hd).1 e, mul_assoc, hwy]
  by_cases h0 : aeval t s = 0
  · simp [h0]
  obtain ⟨m, s, rfl, hs⟩ := split s h0
  obtain ⟨a, b, hab⟩ := (irreducible_X.coprime_iff_not_dvd.2 hs).pow_left (m := m + n + 1)
  convert add_mem (vanish (a * p) s hs) (laurent (b * p) m) using 1
  replace hab := congrArg (aeval t) hab
  simp only [map_mul, map_add, map_pow, aeval_X, map_one] at hab h0 ⊢
  have := right_ne_zero_of_mul h0
  field_simp
  linear_combination -(aeval t p * w) * hab

theorem exists_unobstructed [Algebra.IsAlgebraic K⟮t⟯ Ω] (ht : t ≠ 0) (e : Ω) :
    ∃ p : K[X], p ≠ 0 ∧ aeval e p * e ∈ unobstructed K t := by
  obtain ⟨Y, hY⟩ := (Algebra.IsIntegral.isIntegral (R := K⟮t⟯) e).fg_adjoin_singleton
  choose S hS h using exists_fg (K := K) ht
  let L := (unobstructed K t).mkQ ∘ₗ LinearMap.mulRight K e ∘ₗ (aeval (R := K) e).toLinearMap
  have hL (p : K[X]) : L p ∈ (Y.sup S).map (unobstructed K t).mkQ := by
    have : aeval e p * e ∈ Submodule.span K⟮t⟯ (Y : Set Ω) := by
      rw [hY, Subalgebra.mem_toSubmodule, ← aeval_map_algebraMap K⟮t⟯]
      exact mul_mem (aeval_mem_adjoin_singleton _ _) (Algebra.self_mem_adjoin_singleton _ _)
    obtain ⟨x, -, hx⟩ := Submodule.mem_span_finset.1 this
    change aeval e p * e ∈ Submodule.comap (unobstructed K t).mkQ (.map _ _)
    rw [Submodule.comap_map_mkQ, sup_comm, ← hx]
    exact sum_mem fun y hy => sup_le_sup_right (Finset.le_sup (f := S) hy) _ (h y _ (x y).2)
  have := Module.Finite.iff_fg.2 ((Submodule.fg_finset_sup Y S fun y _ => hS y).map (unobstructed K t).mkQ)
  by_contra! H
  refine Polynomial.not_finite (R := K) (.of_injective (L.codRestrict _ hL) ?_)
  exact (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun h0 =>
    H p h0 ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hp))

theorem exists_function [Algebra.IsAlgebraic K⟮t⟯ Ω] (ht : t ≠ 0) (hW : ∀ c, algebraMap K Ω c ∈ W)
    (hWt : W.valuation t < 1) {e : Ω} (he : 1 < W.valuation e) :
    ∃ f ≠ 0, ∀ X : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ X) →
      (t⁻¹ ∈ X → f ∈ X) ∧ (X.valuation t < 1 → X.valuation e < 1 → X.valuation f < 1) := by
  obtain ⟨p, hp, f, hf⟩ := exists_unobstructed (K := K) ht e
  refine ⟨f, ?_, fun X hX => ⟨(hf X hX).1, fun h he => ?_⟩⟩
  · rintro rfl
    have : W.valuation.IsTrivialOn K := ⟨fun _ => valuation_const hW⟩
    have h := (hf W hW).2 hWt
    rw [sub_zero, map_mul, valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X e he hp,
      ← pow_succ] at h
    exact h.not_ge (one_le_pow₀ he.le)
  · simpa only [sub_sub_cancel] using
      X.valuation.map_sub_lt (mul_lt_one (aeval_mem hX (X.nonunits_subset he) p) he) ((hf X hX).2 h)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Connected
