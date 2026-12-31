import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.ValuationRingLocalization

namespace MumfordTateTateForms

noncomputable section

theorem lmC5_close {F : Type*} [NormedField F] [IsUltrametricDist F] {a b : F}
    (h : ‖a - b‖ < 1) : ‖a‖ < 1 ↔ ‖b‖ < 1 := by
  constructor
  · intro ha
    have e : b = a + (b - a) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha (by rwa [norm_sub_rev]))
  · intro hb
    have e : a = b + (a - b) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hb h)

theorem lmC5_fixed {K E : Type} [Field K] [Field E] [Algebra K E] [IsGalois K E] (b : E)
    (hb : ∀ g : Gal(E/K), g b = b) : ∃ k : K, algebraMap K E k = b := by
  have h := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K E)
  rw [IntermediateField.fixingSubgroup_bot] at h
  have hb' : b ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(E/K)) := fun g => hb g
  rw [h, IntermediateField.mem_bot] at hb'
  exact hb'

section place

variable {q : ℕ} [Fact q.Prime] (ι : Qb →+* PadicAlgCl q)

theorem lmC5_inert_of {σ : ℂ ≃+* ℂ}
    (hB : ∀ b : integralClosure ℤ Qb, ‖ι (lmC5_res σ (b : Qb)) - ι b‖ < 1) : Inert ι σ := by
  intro x y hy hx
  have hyr : y = lmC5_res σ x := Subtype.ext hy
  subst hyr
  obtain ⟨a, d, hd, had⟩ := lmC5_loc ι x hx
  set τ := lmC5_res σ
  have hD : ‖ι d‖ = 1 := norm_eq_one_of_notMem_placePrimeIdeal ι hd
  have hda : ‖ι (τ d) - ι d‖ < 1 := hB d
  have haa : ‖ι (τ a) - ι a‖ < 1 := hB a
  have hA : ‖ι a‖ ≤ 1 := norm_embedding_integralClosure_le_one ι a
  have hD' : ‖ι (τ d)‖ = 1 := by
    have e : ι (τ d) = ι d + (ι (τ d) - ι d) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hD]; exact ne_of_gt hda), hD]
    exact max_eq_left hda.le
  have e1 : ι (τ x) * ι (τ d) = ι (τ a) := by rw [← map_mul, ← map_mul, had]
  have e0 : ι x * ι d = ι a := by rw [← map_mul, had]
  have key : (ι (τ x) - ι x) * (ι d * ι (τ d)) =
      (ι (τ a) - ι a) * ι d + ι a * (ι d - ι (τ d)) := by
    linear_combination (ι d) * e1 - (ι (τ d)) * e0
  have hn : ‖ι (τ x) - ι x‖ = ‖(ι (τ a) - ι a) * ι d + ι a * (ι d - ι (τ d))‖ := by
    rw [← key, norm_mul, norm_mul, hD, hD', mul_one, mul_one]
  rw [hn]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hD, mul_one]; exact haa
  · rw [norm_mul, norm_sub_rev]
    nlinarith [norm_nonneg (ι a), norm_nonneg (ι (τ d) - ι d)]

theorem lmC5_range (ι' : Qb →+* PadicAlgCl q) (y : Qb) : ∃ w : Qb, ι w = ι' y := by
  let E := algebraicClosure ℚ (PadicAlgCl q)
  have hE : ∀ (f : Qb →+* PadicAlgCl q) (z : Qb), f z ∈ E := fun f z => by
    rw [mem_algebraicClosure_iff]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).algHom f.toRatAlgHom
  let ι₀ : Qb →+* E := ι.codRestrict E (hE ι)
  letI : Algebra Qb E := ι₀.toAlgebra
  haveI : IsScalarTower ℚ Qb E := IsScalarTower.of_algebraMap_eq (fun r => by
    show algebraMap ℚ E r = ι₀ (algebraMap ℚ Qb r)
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim (algebraMap ℚ E) (ι₀.comp (algebraMap ℚ Qb)))) r)
  haveI : Algebra.IsIntegral Qb E :=
    ⟨fun e => (Algebra.IsIntegral.isIntegral (R := ℚ) e).tower_top⟩
  obtain ⟨w, hw⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qb) (K := E)).2
    ⟨ι' y, hE ι' y⟩
  exact ⟨w, congrArg Subtype.val hw⟩

end place

end

end MumfordTateTateForms
