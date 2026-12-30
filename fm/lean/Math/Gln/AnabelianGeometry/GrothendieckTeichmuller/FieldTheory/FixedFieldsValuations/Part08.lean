import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private def IsValuationImage (a : GeometricGaloisGroup₂) (V W : ValuationSubring RatFuncClosure₂) : Prop := ∀ x, a.1 x ∈ W ↔ x ∈ V

private theorem cancel (a : GeometricGaloisGroup₂) (x : RatFuncClosure₂) : a.1 ((a⁻¹).1 x) = x := a.1.apply_symm_apply x

private theorem isValuationImage_symm {a : GeometricGaloisGroup₂} {V W : ValuationSubring RatFuncClosure₂} (h : IsValuationImage a V W) : IsValuationImage a⁻¹ W V := by
  intro x
  rw [← h, cancel]

private theorem exists_isValuationImage (a : GeometricGaloisGroup₂) (V : ValuationSubring RatFuncClosure₂) : ∃ W, IsValuationImage a V W := by
  refine ⟨V.comap (a.1.symm : RatFuncClosure₂ →+* RatFuncClosure₂), fun x => ?_⟩
  rw [ValuationSubring.mem_comap]
  simp

private theorem isValuationImage_valuation_lt_one_iff {a : GeometricGaloisGroup₂} {V W : ValuationSubring RatFuncClosure₂} (h : IsValuationImage a V W) (x : RatFuncClosure₂) :
    W.valuation (a.1 x) < 1 ↔ V.valuation x < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h,
    map_eq_zero]

private theorem isValuationImage_valuation_eq_one {a : GeometricGaloisGroup₂} {V W : ValuationSubring RatFuncClosure₂} (h : IsValuationImage a V W) {x : RatFuncClosure₂}
    (hx : a.1 x = x) (h1 : V.valuation x = 1) : W.valuation x = 1 := by
  rw [← hx]
  refine le_antisymm ?_ (not_lt.1 ?_)
  · rw [ValuationSubring.valuation_le_one_iff, h, ← ValuationSubring.valuation_le_one_iff]
    exact h1.le
  · rw [isValuationImage_valuation_lt_one_iff h]
    exact not_lt.2 h1.ge

private theorem isValuationImage_geo {a : GeometricGaloisGroup₂} {V W : ValuationSubring RatFuncClosure₂} (h : IsValuationImage a V W) (hV : Geo V) :
    Geo W := by
  intro c
  have e : a.1 c = c := a.2 c
  rw [← e, h]
  exact hV c

private theorem conj_mem_Ine_of_Rl {a : GeometricGaloisGroup₂} {V W : ValuationSubring RatFuncClosure₂} (h : IsValuationImage a V W) {b : GeometricGaloisGroup₂}
    (hb : b ∈ Ine V) : a * b * a⁻¹ ∈ Ine W := by
  intro v hv
  have h1 := (isValuationImage_valuation_lt_one_iff h _).2 (hb _ ((isValuationImage_symm h v).2 hv))
  rw [map_sub, cancel] at h1
  exact h1

theorem conjugacyStatement_holds : ConjugacyStatement := by
  constructor
  · unfold InertiaOutsideCusps
    refine @Subgroup.is_normal_topologicalClosure _ _ _ _ _ ⟨fun n hn g => ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem b hb =>
      apply Subgroup.subset_closure
      obtain ⟨V, ⟨hV, h0, h1⟩, hb⟩ := Set.mem_iUnion₂.1 hb
      obtain ⟨W, h⟩ := exists_isValuationImage g V
      have e : g.1 tt = tt := g.1.commutes _
      exact Set.mem_iUnion₂.2 ⟨W, ⟨isValuationImage_geo h hV, isValuationImage_valuation_eq_one h e h0,
        isValuationImage_valuation_eq_one h (by rw [map_sub, map_one, e]) h1⟩, conj_mem_Ine_of_Rl h hb⟩
    | one => simp
    | mul x y _ _ hx hy =>
      have e : g * (x * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
      rw [e]
      exact mul_mem hx hy
    | inv x _ hx =>
      have e : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [e]
      exact inv_mem hx
  · intro V a hV
    obtain ⟨W, h⟩ := exists_isValuationImage a V
    refine ⟨W, isValuationImage_geo h hV, fun u hu h1 => ?_, ?_⟩
    · rw [← hu]
      exact (isValuationImage_valuation_lt_one_iff h u).2 h1
    · ext b
      constructor
      · intro hb
        exact ⟨_, conj_mem_Ine_of_Rl (isValuationImage_symm h) hb, by group⟩
      · rintro ⟨c, hc, rfl⟩
        exact conj_mem_Ine_of_Rl h hc

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
