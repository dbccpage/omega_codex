import Mathlib

namespace AbsoluteGrothendieck.W72.Sex
open Matrix

section
variable {K : Type} [NormedField K] {E : Type} [AddCommGroup E] [Module K E]

noncomputable def familyCoordMatrix {m : ℕ} {S : Submodule K E} (b : Module.Basis (Fin m) K S) {ι : Type} (O : ι → E)
    (hO : ∀ i, O i ∈ S) (s : Fin m → ι) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun j l => b.equivFun ⟨O (s l), hO (s l)⟩ j

theorem familyCoordMatrix_update {m : ℕ} {S : Submodule K E} (b : Module.Basis (Fin m) K S) {ι : Type} (O : ι → E)
    (hO : ∀ i, O i ∈ S) (s : Fin m → ι) (l : Fin m) (i : ι) :
    familyCoordMatrix b O hO (Function.update s l i) =
      (familyCoordMatrix b O hO s).updateCol l (fun j => b.equivFun ⟨O i, hO i⟩ j) := by
  ext j l'
  by_cases h : l' = l
  · subst h; simp [familyCoordMatrix, Matrix.updateCol_self]
  · simp [familyCoordMatrix, Matrix.updateCol_ne h, Function.update_of_ne h]

theorem eq_sum_cramer_familyCoordMatrix {m : ℕ} {S : Submodule K E} (b : Module.Basis (Fin m) K S) {ι : Type} (O : ι → E)
    (hO : ∀ i, O i ∈ S) (s : Fin m → ι) (hd : (familyCoordMatrix b O hO s).det ≠ 0) (i : ι) :
    O i = ∑ l, ((familyCoordMatrix b O hO (Function.update s l i)).det / (familyCoordMatrix b O hO s).det) • O (s l) := by
  have hc := Matrix.mulVec_cramer (familyCoordMatrix b O hO s) (fun j => b.equivFun ⟨O i, hO i⟩ j)
  have key : (⟨O i, hO i⟩ : S) = ∑ l, ((familyCoordMatrix b O hO (Function.update s l i)).det /
      (familyCoordMatrix b O hO s).det) • (⟨O (s l), hO (s l)⟩ : S) := by
    apply b.equivFun.injective
    rw [map_sum]
    funext j
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := congrFun hc j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [← familyCoordMatrix_update] at h1
    calc b.equivFun ⟨O i, hO i⟩ j
        = ((familyCoordMatrix b O hO s).det)⁻¹ * ((familyCoordMatrix b O hO s).det * b.equivFun ⟨O i, hO i⟩ j) := by
          field_simp
      _ = ((familyCoordMatrix b O hO s).det)⁻¹ * ∑ l, familyCoordMatrix b O hO s j l *
            (familyCoordMatrix b O hO (Function.update s l i)).det := by rw [h1]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [familyCoordMatrix, Matrix.of_apply]
          ring
  have := congrArg Subtype.val key
  simpa [Submodule.coe_sum] using this

theorem linearIndependent_iff_det_familyCoordMatrix {m : ℕ} {S : Submodule K E} (b : Module.Basis (Fin m) K S) {ι : Type} (O : ι → E)
    (hO : ∀ i, O i ∈ S) (s : Fin m → ι) :
    LinearIndependent K (O ∘ s) ↔ (familyCoordMatrix b O hO s).det ≠ 0 := by
  have e1 : LinearIndependent K (O ∘ s) ↔ LinearIndependent K (fun l => (⟨O (s l), hO (s l)⟩ : S)) := by
    constructor
    · intro h
      exact LinearIndependent.of_comp S.subtype (by simpa [Function.comp_def] using h)
    · intro h
      have := h.map' S.subtype (Submodule.ker_subtype S)
      simpa [Function.comp_def] using this
  have e2 : LinearIndependent K (fun l => (⟨O (s l), hO (s l)⟩ : S)) ↔
      LinearIndependent K (familyCoordMatrix b O hO s).col := by
    have hcol : (familyCoordMatrix b O hO s).col = fun l => b.equivFun ⟨O (s l), hO (s l)⟩ := by
      funext l j; rfl
    rw [hcol]
    constructor
    · intro h
      exact h.map' b.equivFun.toLinearMap (LinearEquiv.ker _)
    · intro h
      exact LinearIndependent.of_comp b.equivFun.toLinearMap h
  rw [e1, e2, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem exists_basis_integral_combinations {ι : Type} [Fintype ι] [DecidableEq ι] (O : ι → E) {m : ℕ}
    (hm : Module.finrank K (Submodule.span K (Set.range O)) = m) :
    ∃ s : Fin m → ι, LinearIndependent K (O ∘ s) ∧
      ∀ i, ∃ la : Fin m → K, (∀ l, ‖la l‖ ≤ 1) ∧ O i = ∑ l, la l • O (s l) := by
  set S := Submodule.span K (Set.range O)
  haveI : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range O)
  let b : Module.Basis (Fin m) K S := Module.finBasisOfFinrankEq K S hm
  have hO : ∀ i, O i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K O
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hsp]; exact hm
  let e : κ ≃ Fin m := Fintype.equivFinOfCardEq hcard
  have h0 : LinearIndependent K (O ∘ (a ∘ e.symm)) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hd0 := (linearIndependent_iff_det_familyCoordMatrix b O hO _).mp h0
  haveI : Nonempty (Fin m → ι) := ⟨a ∘ e.symm⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun s : Fin m → ι => ‖(familyCoordMatrix b O hO s).det‖
  have hpos : 0 < ‖(familyCoordMatrix b O hO s).det‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hd0) (hs _)
  have hd : (familyCoordMatrix b O hO s).det ≠ 0 := norm_pos_iff.mp hpos
  refine ⟨s, (linearIndependent_iff_det_familyCoordMatrix b O hO s).mpr hd, fun i => ⟨_, fun l => ?_, eq_sum_cramer_familyCoordMatrix b O hO s hd i⟩⟩
  rw [norm_div]
  exact div_le_one_of_le₀ (hs _) (norm_nonneg _)

end
end AbsoluteGrothendieck.W72.Sex
