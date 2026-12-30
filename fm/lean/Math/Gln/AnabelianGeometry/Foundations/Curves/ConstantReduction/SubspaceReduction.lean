import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReducedBasis
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.CommonDenominator

noncomputable section

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem exists_eq_algebraMap_mul_reduction_ne_zero {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    (hG : C.IsGaussReduction s u rd) (hK0 : ∀ c : K, algebraMap K C.F c ∈ C.F₀)
    (hli : ∀ (n : ℕ) (x : Fin n → C.F), (∀ i, x i ∈ C.F₀) → LinearIndependent K x →
      LinearIndependent Ω x)
    {h : C.F} (hh : h ∈ Submodule.span Ω (C.F₀ : Set C.F)) (h0 : h ≠ 0) :
    ∃ (α : Ω) (m : u), rd m ≠ 0 ∧ h = algebraMap Ω C.F α * m := by
  classical
  obtain ⟨n, b, c, hb, hbi, rfl⟩ := exists_linearIndependent_sum_repr_of_mem_span C.F₀ hK0 hh
  have hne : ∃ i, c i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact h0 (by simp [hall])
  obtain ⟨i0, hi0⟩ := hne
  have hnon : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => s.w.valuation (c i)) hnon
  have hj0 : c j ≠ 0 := by
    intro h0
    have := hj i0 (Finset.mem_univ _)
    rw [h0, Valuation.map_zero] at this
    exact hi0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le'))
  let c' : Fin n → Ω := fun i => c i / c j
  have hc' : ∀ i, c' i ∈ s.w := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff]
    simp only [c', map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
  have hm := ((hG n b c' hb hbi).1).2 hc'
  have e := (hG n b c' hb hbi).2 hm hc'
  refine ⟨c j, ⟨_, hm⟩, ?_, ?_⟩
  · rw [e]
    intro h0'
    have := (Fintype.linearIndependent_iff.1 (hli n b hb hbi))
      (fun i => s.ρ ⟨c' i, hc' i⟩) (by simpa [Algebra.smul_def] using h0') j
    have h1 : (⟨c' j, hc' j⟩ : s.w) = 1 := Subtype.ext (by simp [c', div_self hj0])
    rw [h1, map_one] at this
    exact one_ne_zero this
  · simp only [c']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hj0]

end Cv

theorem gaussReductionReducedBases_holds : GaussReductionReducedBases := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s hs u rd hR
  obtain ⟨-, -, -, hK0, htop0, hli0, -, -, -, -, -⟩ := hC
  obtain ⟨-, hloc, -, -, -, hG⟩ := hR
  have htop : ∀ x : C.F, x ∈ Subfield.closure ((C.F₀ : Set C.F) ∪ Set.range (algebraMap Ω C.F)) := by
    intro x
    have hx : x ∈ C.FunctionSubfieldOver ⊤ := by rw [htop0]; exact Subfield.mem_top x
    unfold Cv.FunctionSubfieldOver at hx
    simpa [Set.image_univ] using hx
  intro U hUf
  let e := Module.finBasis Ω U
  obtain ⟨h, hh, hh0, hhx⟩ := exists_common_denominator_mem_span_subfield C.F₀ htop _ (fun j => ((e j : U) : C.F))
  obtain ⟨α, m, hm, hα⟩ := C.exists_eq_algebraMap_mul_reduction_ne_zero hG hK0 hli0 hh hh0
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα; exact hh0 hα
  have hmu : IsUnit m := isUnit_of_map_unit rd m (isUnit_iff_ne_zero.2 hm)
  have hm0 : (m : C.F) ≠ 0 := by
    intro h0; apply hm; rw [show m = 0 from Subtype.ext h0, map_zero]
  let μ : C.F →ₗ[Ω] C.F := LinearMap.mulLeft Ω (m : C.F)
  have hy : ∀ j, (m : C.F) * ((e j : U) : C.F) ∈ Submodule.span Ω (C.F₀ : Set C.F) := by
    intro j
    have e1 : (m : C.F) = algebraMap Ω C.F α⁻¹ * h := by
      rw [hα, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα0, map_one, one_mul]
    rw [e1, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hhx j)
  obtain ⟨N, v, hv, hvK, hvs⟩ := exists_linearIndependent_forall_mem_span_range C.F₀ hK0 (fun j => (m : C.F) * ((e j : U) : C.F)) hy
  have hU' : U.map μ ≤ Submodule.span Ω (Set.range v) := by
    rintro _ ⟨x, hx, rfl⟩
    have ex := e.sum_repr ⟨x, hx⟩
    have ex' := congr_arg Subtype.val ex
    simp only [Submodule.coe_sum, Submodule.coe_smul] at ex'
    rw [LinearMap.mulLeft_apply, ← ex', Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (hvs j)
  obtain ⟨n, b', hsp', hli', hlr'⟩ := C.exists_basis_linearIndependent_reduction hG v hv hvK (hli0 N v hv hvK) _ hU'
  let mi : u := ↑(hmu.unit⁻¹)
  have h1 : mi * m = 1 := by
    rw [show m = ↑hmu.unit from hmu.unit_spec.symm]; exact hmu.unit.inv_mul
  have hmi : (mi : C.F) * m = 1 := congr_arg Subtype.val h1
  have hmi0 : (mi : C.F) ≠ 0 := left_ne_zero_of_mul_eq_one hmi
  have hrdmi : rd mi ≠ 0 := by
    have := congr_arg rd h1
    rw [map_mul, map_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hk : ∀ a : C.F, a ≠ 0 → LinearMap.ker (LinearMap.mulLeft Ω a) = ⊥ := by
    intro a ha
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.mulLeft_apply] at hx
    exact (mul_eq_zero.1 hx).resolve_left ha
  let μi : C.F →ₗ[Ω] C.F := LinearMap.mulLeft Ω (mi : C.F)
  refine ⟨n, fun i => mi * b' i, ?_, ?_, ?_⟩
  · have e2 : (Set.range fun i => ((mi * b' i : u) : C.F)) = μi '' Set.range fun i => (b' i : C.F) := by
      rw [← Set.range_comp]; rfl
    rw [e2, ← Submodule.map_span, hsp', ← Submodule.map_comp]
    have : μi.comp μ = LinearMap.id := LinearMap.ext fun x => by
      simp only [μi, μ, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
      rw [← mul_assoc, hmi, one_mul]
    rw [this, Submodule.map_id]
  · have e3 : (fun i => ((mi * b' i : u) : C.F)) = μi ∘ fun i => (b' i : C.F) := rfl
    rw [e3]; exact hli'.map' μi (hk _ hmi0)
  · have e4 : (fun i => rd (mi * b' i)) = (LinearMap.mulLeft Ω (rd mi)) ∘ fun i => rd (b' i) := by
      funext i; simp [map_mul]
    rw [e4]; exact hlr'.map' _ (hk _ hrdmi)

end PadicSections.G.ThetaVarieties
