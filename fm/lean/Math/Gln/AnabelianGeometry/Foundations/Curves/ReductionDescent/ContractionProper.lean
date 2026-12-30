import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_valuationSubring_comap_eq₇ {F F' : Type} [Field F] [Field F'] (i : F →+* F')
    (P : ValuationSubring F) : ∃ B : ValuationSubring F', B.comap i = P := by
  let A : Subring F' := P.toSubring.map i
  let e : P.toSubring ≃+* A := P.toSubring.equivMapOfInjective i i.injective
  let I : Ideal A := Ideal.comap (e.symm : A →+* P.toSubring) (IsLocalRing.maximalIdeal P)
  have hI : I ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal P).ne_top
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨B, ?_⟩
  ext y
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hy => ?_, fun hy => hAB ⟨y, hy, rfl⟩⟩
  by_contra hyP
  have hy0 : y ≠ 0 := fun h => hyP (h ▸ P.zero_mem)
  have hinv : y⁻¹ ∈ P := (P.mem_or_inv_mem y).resolve_left hyP
  have hnu : y⁻¹ ∈ P.nonunits :=
    (ValuationSubring.mem_nonunits_iff_or _).2 (Or.inr (by simpa using hyP))
  obtain ⟨hm, hmax⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).1 hnu
  let a : A := e ⟨y⁻¹, hm⟩
  have ha : (a : F') = i y⁻¹ := rfl
  have haI : a ∈ I := by
    change (e.symm a) ∈ IsLocalRing.maximalIdeal P
    have : e.symm a = ⟨y⁻¹, hm⟩ := e.symm_apply_apply _
    rw [this]; exact hmax
  have hB : i y⁻¹ ∈ B.nonunits := by
    have := hIB ⟨a, haI, rfl⟩
    simpa [ha] using this
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hB with h | h
  · exact hy0 (by simpa using h)
  · exact h (by simpa [map_inv₀] using hy)

theorem comap_ne_top_of_finiteDimensional {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (W : ValuationSubring L) (hW : W ≠ ⊤) :
    W.comap (algebraMap K L) ≠ ⊤ := by
  intro h
  have hK : ∀ c : K, algebraMap K L c ∈ W := fun c => by
    have : c ∈ W.comap (algebraMap K L) := h ▸ ValuationSubring.mem_top c
    exact ValuationSubring.mem_comap.1 this
  apply hW
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hx
  let S : Subalgebra K L :=
    { carrier := W
      mul_mem' := fun ha hb => W.mul_mem _ _ ha hb
      one_mem' := W.one_mem
      add_mem' := fun ha hb => W.add_mem _ _ ha hb
      zero_mem' := W.zero_mem
      algebraMap_mem' := hK }
  have hint : IsIntegral K x⁻¹ := Algebra.IsIntegral.isIntegral _
  have hxa : x ∈ Algebra.adjoin K ({x⁻¹} : Set L) := by
    have h1 : x ∈ IntermediateField.adjoin K ({x⁻¹} : Set L) := by
      have := inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹)
      rwa [inv_inv] at this
    have h2 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
    rw [← h2]
    exact h1
  have hle : Algebra.adjoin K ({x⁻¹} : Set L) ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hinv)
  exact hx (hle hxa)

end G
end PadicSections
