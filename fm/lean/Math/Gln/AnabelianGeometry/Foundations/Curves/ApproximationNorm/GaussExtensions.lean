import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ApproximationNormBounds

theorem valuation_lt_one_iff_inv_not_mem₂ {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : A.valuation x ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hx
  rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h1)]
  simp [hx]

theorem valuation_eq_one_iff_mem_inv_mem₄ {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ (x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A) := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 : A.valuation x ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hx
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h1)]
  simp only [ne_eq, hx, not_false_eq_true, true_and]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem comap_valuation_lt_one_iff₅ {L L' : Type} [Field L] [Field L'] (f : L →+* L') (B : ValuationSubring L') (x : L) :
    (B.comap f).valuation x < 1 ↔ B.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_inv_not_mem₂, valuation_lt_one_iff_inv_not_mem₂, ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff f f.injective]

theorem comap_valuation_eq_one_iff {L L' : Type} [Field L] [Field L'] (f : L →+* L') (B : ValuationSubring L') (x : L) :
    (B.comap f).valuation x = 1 ↔ B.valuation (f x) = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem₄, valuation_eq_one_iff_mem_inv_mem₄, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    ne_eq, ne_eq, map_eq_zero_iff f f.injective]

theorem exists_comap_algebraMap_eq {K E : Type} [Field K] [Field E] [Algebra K E] (G : ValuationSubring K) :
    ∃ B : ValuationSubring E, B.comap (algebraMap K E) = G := by
  obtain ⟨B, hAB⟩ := (G.toLocalSubring.map (algebraMap K E)).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hAB
  refine ⟨B, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxG
    have hx0 : x ≠ 0 := by rintro rfl; exact hxG G.zero_mem
    have hxi : x⁻¹ ∈ G := (G.mem_or_inv_mem x).resolve_left hxG
    have hyA : algebraMap K E x⁻¹ ∈ (G.toLocalSubring.map (algebraMap K E)).toSubring :=
      Subring.mem_map.2 ⟨x⁻¹, hxi, rfl⟩
    let y : (G.toLocalSubring.map (algebraMap K E)).toSubring := ⟨_, hyA⟩
    have hyB : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap K E x, hx⟩, ?_⟩
      apply Subtype.ext
      change algebraMap K E x⁻¹ * algebraMap K E x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hy : IsUnit y := IsLocalHom.map_nonunit y hyB
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hy
    have hz' : algebraMap K E x⁻¹ * (z : E) = 1 := congrArg Subtype.val hz
    have hzx : (z : E) = algebraMap K E x := by
      rw [map_inv₀] at hz'
      have h0 : algebraMap K E x ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).2 hx0
      field_simp at hz'
      exact hz'
    obtain ⟨w, hw, hwz⟩ := Subring.mem_map.1 z.2
    rw [hzx] at hwz
    exact hxG ((algebraMap K E).injective hwz ▸ hw)
  · intro hx
    exact hle (Subring.mem_map.2 ⟨x, hx, rfl⟩)

theorem valuation_prod_sub_one_lt_one {L ι : Type} [Field L] (B : ValuationSubring L) (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, B.valuation (f i - 1) < 1) : B.valuation (∏ i ∈ s, f i - 1) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa : B.valuation (f a) ≤ 1 := by
      have e0 : f a = (f a - 1) + 1 := by ring
      rw [e0]; exact Valuation.map_add_le _ h1.le (by rw [map_one])
    have e : f a * ∏ i ∈ s, f i - 1 = f a * (∏ i ∈ s, f i - 1) + (f a - 1) := by ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ h1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hfa) h2

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gs_of_comap_eq (M : GaussModel b F) {U U' : ValuationSubring F}
    (h : U.comap (algebraMap Ω⟮M.t⟯ F) = U'.comap (algebraMap Ω⟮M.t⟯ F)) (hU : LiesOverGaussPoint₂ b M.t U) : LiesOverGaussPoint₂ b M.t U' := by
  have hc : ∀ c : Ω, algebraMap Ω F c = algebraMap Ω⟮M.t⟯ F (algebraMap Ω Ω⟮M.t⟯ c) := fun c =>
    IsScalarTower.algebraMap_apply Ω Ω⟮M.t⟯ F c
  have hmem : ∀ x : Ω⟮M.t⟯, algebraMap _ F x ∈ U ↔ algebraMap _ F x ∈ U' := fun x => by
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, h]
  refine ⟨fun c => ?_, fun c hc' => ?_⟩
  · rw [← hU.1 c, hc, hmem]
  · have ht : M.t - algebraMap Ω F c =
        algebraMap Ω⟮M.t⟯ F (AdjoinSimple.gen Ω M.t - algebraMap Ω Ω⟮M.t⟯ c) := by
      rw [map_sub, AdjoinSimple.algebraMap_gen, hc]
    have h1 := hU.2 c hc'
    rw [ht] at h1 ⊢
    exact (comap_valuation_eq_one_iff (algebraMap Ω⟮M.t⟯ F) U' _).1
      (h ▸ (comap_valuation_eq_one_iff (algebraMap Ω⟮M.t⟯ F) U _).2 h1)

end

end ApproximationNormBounds
end PadicSections.G.LocalCurveModels
