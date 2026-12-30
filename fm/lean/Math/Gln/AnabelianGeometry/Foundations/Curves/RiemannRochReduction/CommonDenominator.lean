import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.CommonCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochReduction.EchelonForm

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem exists_rational_basis (C : Cv K Ω) (E : IntermediateField K Ω) (U : Submodule Ω C.F)
    [FiniteDimensional Ω U] (hO : C.IsSpannedOverSubfield E U) :
    ∃ (n : ℕ) (f : Fin n → C.F), (∀ j, f j ∈ C.FunctionSubfieldOver E ∧ f j ∈ U) ∧ LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = U := by
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver E)
  let v : b → U := fun x => ⟨x, (hbS x.2).1⟩
  have hv : LinearIndependent Ω v := LinearIndependent.of_comp U.subtype (by exact hli)
  have : Finite b := hv.finite
  let e := (Finite.equivFin b).symm
  refine ⟨Nat.card b, fun i => ((e i : b) : C.F), fun j => ⟨(hbS (e j).2).2, (hbS (e j).2).1⟩,
    hli.comp e e.injective, ?_⟩
  have hr : Set.range (fun i => ((e i : b) : C.F)) = b := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp only [Equiv.apply_symm_apply]⟩
  rw [hr, hspan]
  exact hO.symm

theorem exists_common_denominator_unit (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω)
    (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (E : IntermediateField K Ω) {n : ℕ} (f : Fin n → C.F) (hf : ∀ j, f j ∈ C.FunctionSubfieldOver E) :
    ∃ M : C.F, M ≠ 0 ∧ M ∈ u ∧ M⁻¹ ∈ u ∧ ∀ j, IsFiniteCombination C E ⊥ (f j * M) := by
  have hrep1 : IsFiniteCombination C E ⊥ (1 : C.F) := by
    have := isFiniteCombination_smul_single C E ⊥ (a := 1) (x := 1) (one_mem E) (one_mem _)
    rwa [one_smul] at this
  have h : ∀ j, ∃ N M : C.F, IsFiniteCombination C E ⊥ N ∧ IsFiniteCombination C E ⊥ M ∧ M ≠ 0 ∧ M ∈ u ∧
      M⁻¹ ∈ u ∧ f j = N / M := by
    intro j
    obtain ⟨N, M, hN, hM, hMu, hMi, hfe⟩ := exists_div_finiteCombination_unit_denominator hp hU C hC s u rd rp hR E (hf j)
    by_cases hM0 : M = 0
    · refine ⟨0, 1, isFiniteCombination_zero C E ⊥, hrep1, one_ne_zero, one_mem u, by simp [one_mem u], ?_⟩
      rw [hfe, hM0, div_zero, zero_div]
    · exact ⟨N, M, hN, hM, hM0, hMu, hMi, hfe⟩
  choose N M hN hM hM0 hMu hMi hfe using h
  refine ⟨∏ j, M j, Finset.prod_ne_zero_iff.2 fun j _ => hM0 j, prod_mem fun j _ => hMu j, ?_, ?_⟩
  · rw [← Finset.prod_inv_distrib]; exact prod_mem fun j _ => hMi j
  · intro j
    have hprod : IsFiniteCombination C E ⊥ (∏ i ∈ Finset.univ.erase j, M i) :=
      Finset.prod_induction _ (IsFiniteCombination C E ⊥) (fun a b ha hb => isFiniteCombination_mul C E ⊥ ha hb)
        hrep1 (fun i _ => hM i)
    have heq : f j * ∏ i, M i = N j * ∏ i ∈ Finset.univ.erase j, M i := by
      rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ j), hfe j]
      field_simp [hM0 j]
    rw [heq]
    exact isFiniteCombination_mul C E ⊥ (hN j) hprod

end

end PadicSections.G.Mv
